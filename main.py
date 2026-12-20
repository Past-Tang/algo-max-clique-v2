from _functools import reduce
from _operator import itemgetter as _ig, or_
import gc

gc.disable()
try:
    from posix import environ, listdir, open as _open, read as _read, write as _write, close as _close, _exit, O_RDONLY, O_WRONLY, O_CREAT, O_TRUNC
    _OB = 0
except ImportError:
    from nt import environ, listdir, open as _open, read as _read, write as _write, close as _close, _exit, O_RDONLY, O_WRONLY, O_CREAT, O_TRUNC, O_BINARY as _OB

_BITS = tuple(1 << i for i in range(65))
_SH64 = tuple(i << 6 for i in range(64))


_FB = int.from_bytes
_TM = (
    (63, _FB((b"\xaa" * 8 + b"\x00" * 8) * 32, "little")),
    (126, _FB((b"\xcc" * 16 + b"\x00" * 16) * 16, "little")),
    (252, _FB((b"\xf0" * 32 + b"\x00" * 32) * 8, "little")),
    (504, _FB((b"\x00\xff" * 32 + b"\x00" * 64) * 4, "little")),
    (1008, _FB((b"\x00\x00\xff\xff" * 32 + b"\x00" * 128) * 2, "little")),
    (2016, _FB(b"\x00\x00\x00\x00\xff\xff\xff\xff" * 32 + b"\x00" * 256, "little")),
)


_SS48 = tuple(str(i).encode() for i in range(48))
_SP48 = tuple(s + b" " for s in _SS48)


def _build_edge_table(mn):
    if mn <= 48:
        ss = _SS48
        sp = _SP48
    else:
        ss = tuple(str(i).encode() for i in range(mn))
        sp = tuple(s + b" " for s in ss)
    tbl = {}
    bu = 1
    for u in range(mn):
        su = sp[u]
        ru = bu << (u + 1)
        vbit = 1 << ((u + 1) * mn + u)
        for v in range(u + 1, mn):
            tbl[su + ss[v]] = tbl[sp[v] + ss[u]] = ru | vbit
            ru <<= 1
            vbit <<= mn
        bu <<= mn
    return tbl, tuple(i * mn for i in range(mn)), (1 << mn) - 1


def solve_graph(n, m, adj):
    if m <= 2:
        return 1 if m == 0 else 2
    mx = n * (n - 1) >> 1
    if m >= mx - 1:
        return n if m == mx else n - 1

    bits = _BITS
    deg = [a.bit_count() for a in adj]
    md = max(deg)
    if md <= 2:
        if md <= 1:
            return 2
        for v in range(n):
            if deg[v] == 2:
                av = adj[v]
                b1 = av & -av
                if adj[b1.bit_length() - 1] & (av ^ b1):
                    return 3
        return 2

    forced = 0
    alive = (1 << n) - 1
    rem_n = n
    cur_adj = adj

    if md >= n - 2:
        chg = True
        while chg and rem_n > 0:
            chg = False
            tmp = alive
            while tmp:
                lb = tmp & -tmp
                tmp ^= lb
                av = adj[lb.bit_length() - 1] & alive
                d = av.bit_count()
                if d >= rem_n - 2:
                    forced += 1
                    if d == rem_n - 1:
                        alive ^= lb
                        rem_n -= 1
                    else:
                        ub = alive ^ lb ^ av
                        alive ^= lb | ub
                        tmp &= ~ub
                        rem_n -= 2
                    chg = True
        if not alive:
            return forced
        cur_adj = [adj[v] & alive if (alive & bits[v]) else 0 for v in range(n)]
        deg = [a.bit_count() for a in cur_adj]
        if max(deg) == 0:
            return forced + 1

    ord0 = sorted(range(n), key=deg.__getitem__, reverse=True) if rem_n == n else sorted(
        (v for v in range(n) if alive & bits[v]), key=deg.__getitem__, reverse=True
    )
    s1 = ord0[0]
    cand = cur_adj[s1]
    best = 1
    for u in ord0:
        if deg[u] < best:
            break
        if cand & bits[u]:
            best += 1
            cand &= cur_adj[u]
            if not cand:
                break
    if best >= rem_n:
        return forced + best

    non1 = alive ^ cur_adj[s1] ^ bits[s1]
    if non1:
        tries = 4
        for v in ord0:
            if deg[v] < best:
                break
            bv = bits[v]
            if non1 & bv:
                cand = cur_adj[v]
                if cand.bit_count() + 1 > best:
                    sz = 1
                    for u in ord0:
                        if deg[u] < best:
                            break
                        if cand & bits[u]:
                            sz += 1
                            cand &= cur_adj[u]
                            if not cand:
                                break
                    if sz > best:
                        best = sz
                        if best >= rem_n:
                            return forced + best
                break

    if deg[ord0[-1]] < best:
        dead = 0
        for v in reversed(ord0):
            if deg[v] < best:
                dead |= bits[v]
            else:
                break
        cdeg = deg[:]
        while dead:
            alive ^= dead
            if not alive:
                return forced + best
            nd = 0
            t = alive
            while t:
                lb = t & -t
                t ^= lb
                v = lb.bit_length() - 1
                lost = cur_adj[v] & dead
                if lost:
                    d = cdeg[v] - lost.bit_count()
                    cdeg[v] = d
                    if d < best:
                        nd |= lb
            dead = nd
        k = alive.bit_count()
        if k <= best:
            return forced + best
        order = sorted((v for v in ord0 if alive & bits[v]), key=cdeg.__getitem__, reverse=True)
    else:
        k = rem_n
        order = ord0

    if k == best + 1:
        need_d = best
        for o in order:
            if (cur_adj[o] & alive).bit_count() < need_d:
                return forced + best
        return forced + k

    if k <= 22 or m < n * 3:
        q0 = alive
        for _ in range(best):
            c = q0
            while c:
                lb = c & -c
                q0 ^= lb
                c = (c ^ lb) & ~cur_adj[lb.bit_length() - 1]
            if not q0:
                return forced + best

    sh64 = _SH64
    mt = 0
    for i, o in enumerate(order):
        mt |= (cur_adj[o] & alive) << sh64[i]
    for sh, msk in _TM:
        t = ((mt >> sh) ^ mt) & msk
        mt ^= t ^ (t << sh)
    full = (1 << k) - 1
    adj1 = [0] + [(mt >> sh64[o]) & full for o in order]
    comp1 = [0] + [full ^ adj1[i + 1] ^ bits[i] for i in range(k)]

    def bk8(r, p, _a=adj1):
        nonlocal best
        b1 = p & -p
        a1 = p & _a[b1.bit_length()]
        rem = p ^ a1
        r2 = rem ^ b1
        if r2:
            b2 = r2 & -r2
            a2 = p & _a[b2.bit_length()]
            if a2.bit_count() > a1.bit_count():
                rem = p ^ a2
        nd = r + 1
        while rem:
            if r + p.bit_count() <= best:
                return
            vb = rem & -rem
            rem ^= vb
            p ^= vb
            np = p & _a[vb.bit_length()]
            c = np.bit_count()
            if nd + c > best:
                if c == 1:
                    best = nd + 1
                elif c == 2:
                    x = np & -np
                    if _a[x.bit_length()] & (np ^ x):
                        best = nd + 2
                    elif nd + 1 > best:
                        best = nd + 1
                else:
                    bk8(nd, np)

    def expand(p, depth, _a=adj1, _c=comp1):
        nonlocal best
        if depth and p.bit_count() <= 8:
            bk8(depth, p)
            return
        kmin = best - depth
        q = p
        if kmin == 1:
            c = q
            while c:
                lb = c & -c
                q ^= lb
                c &= _c[lb.bit_length()]
            if not q:
                return
            best = depth + 2
            kmin = 2
            c = q
            while c:
                lb = c & -c
                q ^= lb
                c &= _c[lb.bit_length()]
            if not q:
                return
        else:
            for _ in range(kmin):
                c = q
                while c:
                    lb = c & -c
                    q ^= lb
                    c &= _c[lb.bit_length()]
                if not q:
                    return

        nd = depth + 1
        if not (q & (q - 1)):
            np = (p ^ q) & _a[q.bit_length()]
            if np & (np - 1):
                if nd + 2 > best:
                    b1 = np & -np
                    b2 = np ^ b1
                    if not (b2 & (b2 - 1)):
                        if _a[b1.bit_length()] & b2:
                            best = nd + 2
                    else:
                        expand(np, nd)
                elif nd + np.bit_count() > best:
                    expand(np, nd)
            return

        cls = []
        while q:
            c = q
            cm = 0
            while c:
                lb = c & -c
                cm |= lb
                c &= _c[lb.bit_length()]
            q ^= cm
            cls.append(cm)

        av_p = p
        col = kmin + len(cls)
        while cls:
            if depth + col <= best:
                return
            cm = cls.pop()
            av_p ^= cm
            while cm:
                vb = cm & -cm
                cm ^= vb
                np = av_p & _a[vb.bit_length()]
                if np & (np - 1):
                    if nd + 2 > best:
                        b1 = np & -np
                        b2 = np ^ b1
                        if not (b2 & (b2 - 1)):
                            if _a[b1.bit_length()] & b2:
                                best = nd + 2
                                if depth + col <= best:
                                    return
                        else:
                            expand(np, nd)
                            if depth + col <= best:
                                return
                    elif nd + np.bit_count() > best:
                        expand(np, nd)
                        if depth + col <= best:
                            return
            col -= 1

    if k >= 24 and m * 50 >= mx * 39:
        n_cnt = 0
        abort = False
        checked = False

        def expand_g(p, depth, _a=adj1, _c=comp1):
            nonlocal best, n_cnt, abort, checked
            if not checked:
                n_cnt += 1
                if n_cnt == 48:
                    checked = True
                    sum_nd = 0
                    for i in range(1, k + 1):
                        sum_nd += _c[i].bit_count()
                    mean_nd = sum_nd / k
                    if mean_nd >= 2.0:
                        hits = 0
                        tot = 0
                        lo = k - 12 if k > 12 else 0
                        for i in range(k, lo, -1):
                            cv = _c[i]
                            dc = cv.bit_count()
                            if dc >= 2:
                                t = cv
                                ch = 0
                                while t:
                                    lb = t & -t
                                    t ^= lb
                                    ch += (cv & _c[lb.bit_length()]).bit_count()
                                hits += ch
                                tot += dc * (dc - 1)
                        if tot and (hits / tot) - (mean_nd / (k - 1)) >= 0.04:
                            abort = True
                            return
            if depth and p.bit_count() <= 8:
                bk8(depth, p)
                return
            kmin = best - depth
            q = p
            if kmin == 1:
                c = q
                while c:
                    lb = c & -c
                    q ^= lb
                    c &= _c[lb.bit_length()]
                if not q:
                    return
                best = depth + 2
                kmin = 2
                c = q
                while c:
                    lb = c & -c
                    q ^= lb
                    c &= _c[lb.bit_length()]
                if not q:
                    return
            else:
                for _ in range(kmin):
                    c = q
                    while c:
                        lb = c & -c
                        q ^= lb
                        c &= _c[lb.bit_length()]
                    if not q:
                        return

            nd = depth + 1
            if not (q & (q - 1)):
                np = (p ^ q) & _a[q.bit_length()]
                if np & (np - 1):
                    if nd + 2 > best:
                        b1 = np & -np
                        b2 = np ^ b1
                        if not (b2 & (b2 - 1)):
                            if _a[b1.bit_length()] & b2:
                                best = nd + 2
                        else:
                            expand_g(np, nd)
                    elif nd + np.bit_count() > best:
                        expand_g(np, nd)
                return

            cls = []
            while q:
                c = q
                cm = 0
                while c:
                    lb = c & -c
                    cm |= lb
                    c &= _c[lb.bit_length()]
                q ^= cm
                cls.append(cm)

            av_p = p
            col = kmin + len(cls)
            while cls:
                if depth + col <= best:
                    return
                cm = cls.pop()
                av_p ^= cm
                while cm:
                    vb = cm & -cm
                    cm ^= vb
                    np = av_p & _a[vb.bit_length()]
                    if np & (np - 1):
                        if nd + 2 > best:
                            b1 = np & -np
                            b2 = np ^ b1
                            if not (b2 & (b2 - 1)):
                                if _a[b1.bit_length()] & b2:
                                    best = nd + 2
                                    if depth + col <= best:
                                        return
                            else:
                                expand_g(np, nd)
                                if abort or depth + col <= best:
                                    return
                        elif nd + np.bit_count() > best:
                            expand_g(np, nd)
                            if abort or depth + col <= best:
                                return
                col -= 1

        expand_g(full, 0)
        if abort:
            bkt = [0] * k
            cnd = [0] * k
            max_nd = 0
            for i in range(k):
                nd_v = comp1[i + 1].bit_count()
                cnd[i] = nd_v
                bkt[nd_v] |= bits[i]
                if nd_v > max_nd:
                    max_nd = nd_v
            rem = full
            rem_cnt = k
            sl = []
            while rem:
                while not bkt[max_nd]:
                    max_nd -= 1
                    if max_nd == 0:
                        if rem_cnt > best:
                            best = rem_cnt
                            if best >= k:
                                return forced + best
                        t = rem
                        while t:
                            lb = t & -t
                            t ^= lb
                            sl.append(lb.bit_length() - 1)
                        rem = 0
                        break
                if not rem:
                    break
                bm = bkt[max_nd]
                vb = bm & -bm
                bkt[max_nd] = bm ^ vb
                v = vb.bit_length() - 1
                rem ^= vb
                rem_cnt -= 1
                sl.append(v)
                nb = comp1[v + 1] & rem
                while nb:
                    lb = nb & -nb
                    nb ^= lb
                    u = lb.bit_length() - 1
                    du = cnd[u]
                    bkt[du] ^= lb
                    du -= 1
                    cnd[u] = du
                    bkt[du] |= lb
            sl.reverse()
            mt2 = 0
            for i, o in enumerate(sl):
                mt2 |= adj1[o + 1] << sh64[i]
            for sh, msk in _TM:
                t = ((mt2 >> sh) ^ mt2) & msk
                mt2 ^= t ^ (t << sh)
            adj2 = [0] + [(mt2 >> sh64[o]) & full for o in sl]
            comp2 = [0] + [full ^ adj2[i + 1] ^ bits[i] for i in range(k)]

            def bk8_2(r, p, _a=adj2):
                nonlocal best
                b1 = p & -p
                a1 = p & _a[b1.bit_length()]
                rem_b = p ^ a1
                r2 = rem_b ^ b1
                if r2:
                    b2 = r2 & -r2
                    a2 = p & _a[b2.bit_length()]
                    if a2.bit_count() > a1.bit_count():
                        rem_b = p ^ a2
                nd_b = r + 1
                while rem_b:
                    if r + p.bit_count() <= best:
                        return
                    vb = rem_b & -rem_b
                    rem_b ^= vb
                    p ^= vb
                    np = p & _a[vb.bit_length()]
                    c = np.bit_count()
                    if nd_b + c > best:
                        if c == 1:
                            best = nd_b + 1
                        elif c == 2:
                            x = np & -np
                            if _a[x.bit_length()] & (np ^ x):
                                best = nd_b + 2
                            elif nd_b + 1 > best:
                                best = nd_b + 1
                        else:
                            bk8_2(nd_b, np)

            def expand2(p, depth, _a=adj2, _c=comp2):
                nonlocal best
                if depth and p.bit_count() <= 8:
                    bk8_2(depth, p)
                    return
                kmin = best - depth
                q = p
                if kmin == 1:
                    c = q
                    while c:
                        lb = c & -c
                        q ^= lb
                        c &= _c[lb.bit_length()]
                    if not q:
                        return
                    best = depth + 2
                    kmin = 2
                    c = q
                    while c:
                        lb = c & -c
                        q ^= lb
                        c &= _c[lb.bit_length()]
                    if not q:
                        return
                else:
                    for _ in range(kmin):
                        c = q
                        while c:
                            lb = c & -c
                            q ^= lb
                            c &= _c[lb.bit_length()]
                        if not q:
                            return
                nd_b = depth + 1
                if not (q & (q - 1)):
                    np = (p ^ q) & _a[q.bit_length()]
                    if np & (np - 1):
                        if nd_b + 2 > best:
                            b1 = np & -np
                            b2 = np ^ b1
                            if not (b2 & (b2 - 1)):
                                if _a[b1.bit_length()] & b2:
                                    best = nd_b + 2
                            else:
                                expand2(np, nd_b)
                        elif nd_b + np.bit_count() > best:
                            expand2(np, nd_b)
                    return
                cls = []
                while q:
                    c = q
                    cm = 0
                    while c:
                        lb = c & -c
                        cm |= lb
                        c &= _c[lb.bit_length()]
                    q ^= cm
                    cls.append(cm)
                av_p = p
                col = kmin + len(cls)
                while cls:
                    if depth + col <= best:
                        return
                    cm = cls.pop()
                    av_p ^= cm
                    while cm:
                        vb = cm & -cm
                        cm ^= vb
                        np = av_p & _a[vb.bit_length()]
                        if np & (np - 1):
                            if nd_b + 2 > best:
                                b1 = np & -np
                                b2 = np ^ b1
                                if not (b2 & (b2 - 1)):
                                    if _a[b1.bit_length()] & b2:
                                        best = nd_b + 2
                                        if depth + col <= best:
                                            return
                                else:
                                    expand2(np, nd_b)
                                    if depth + col <= best:
                                        return
                            elif nd_b + np.bit_count() > best:
                                expand2(np, nd_b)
                                if depth + col <= best:
                                    return
                    col -= 1

            expand2(full, 0)
    else:
        expand(full, 0)
    return forced + best


def solve_batch(raw):
    bits = _BITS
    if len(raw) < 28000:
        nums = list(map(int, raw.split()))
        g = nums[0]
        pos = 1
        out = []
        for _ in range(g):
            n = nums[pos]
            m = nums[pos + 1]
            pos += 2
            end = pos + (m << 1)
            mx = n * (n - 1) >> 1
            if m <= 2:
                out.append("1" if m == 0 else "2")
            elif m >= mx - 1:
                out.append(str(n if m == mx else n - 1))
            else:
                adj = [0] * n
                it = iter(nums[pos:end])
                for u, v in zip(it, it):
                    adj[u] |= bits[v]
                    adj[v] |= bits[u]
                out.append(str(solve_graph(n, m, adj)))
            pos = end
        return ("\n".join(out) + "\n").encode("ascii")

    lines = raw.splitlines()
    g = int(lines[0])
    pos = 1
    hdrs = []
    max_n = 0
    tot_m = 0
    for _ in range(g):
        ns, ms = lines[pos].split()
        n = int(ns)
        m = int(ms)
        pos += 1
        end = pos + m
        mx = n * (n - 1) >> 1
        hdrs.append((n, m, mx, pos, end))
        if m >= 38 and m < mx - 1:
            if n > max_n:
                max_n = n
            tot_m += m
        pos = end

    use_tbl = max_n and tot_m >= 2000
    if use_tbl:
        tbl, sh, msk = _build_edge_table(max_n)

    out = []
    for n, m, mx, s_i, e_i in hdrs:
        if m <= 2:
            out.append("1" if m == 0 else "2")
        elif m >= mx - 1:
            out.append(str(n if m == mx else n - 1))
        elif m < 38 or not use_tbl:
            adj = [0] * n
            for ln in lines[s_i:e_i]:
                us, vs = ln.split()
                u = int(us)
                v = int(vs)
                adj[u] |= bits[v]
                adj[v] |= bits[u]
            out.append(str(solve_graph(n, m, adj)))
        else:
            mat = reduce(or_, _ig(*lines[s_i:e_i])(tbl))
            adj = [(mat >> s) & msk for s in sh[:n]]
            out.append(str(solve_graph(n, m, adj)))
    return ("\n".join(out) + "\n").encode("ascii")


def main():
    in_d = environ.get("MAKEFUN_INPUT_DIR") or environ.get(b"MAKEFUN_INPUT_DIR") or "/input"
    out_d = environ.get("MAKEFUN_OUTPUT_DIR") or environ.get(b"MAKEFUN_OUTPUT_DIR") or "/output"
    if isinstance(in_d, bytes):
        in_d = in_d.decode()
    if isinstance(out_d, bytes):
        out_d = out_d.decode()
    sep = "\\" if "\\" in in_d else "/"
    for fn in listdir(in_d):
        if fn.endswith(".in"):
            fd = _open(in_d + sep + fn, O_RDONLY | _OB)
            raw = _read(fd, 262144)
            if len(raw) == 262144:
                more = _read(fd, 262144)
                while more:
                    raw += more
                    more = _read(fd, 262144)
            _close(fd)
            ans = solve_batch(raw)
            fdo = _open(out_d + sep + fn[:-3] + ".out", O_WRONLY | O_CREAT | O_TRUNC | _OB, 0o644)
            _write(fdo, ans)
            _close(fdo)
            break
    _exit(0)


if __name__ == "__main__":
    main()
