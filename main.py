from _functools import reduce
from _operator import itemgetter as _ig, or_

try:
    from posix import environ, listdir, open as _open, read as _read, write as _write, _exit, O_RDONLY, O_WRONLY, O_CREAT, O_TRUNC
    _OB = 0
except ImportError:
    from nt import environ, listdir, open as _open, read as _read, write as _write, _exit, O_RDONLY, O_WRONLY, O_CREAT, O_TRUNC, O_BINARY as _OB

_BITS = tuple(1 << i for i in range(49))
_SH64 = tuple(i << 6 for i in range(48))
_FB = int.from_bytes
_M0 = _FB((b"\xaa" * 8 + b"\x00" * 8) * 32, "little")
_M1 = _FB((b"\xcc" * 16 + b"\x00" * 16) * 16, "little")
_M2 = _FB((b"\xf0" * 32 + b"\x00" * 32) * 8, "little")
_M3 = _FB((b"\x00\xff" * 32 + b"\x00" * 64) * 4, "little")
_M4 = _FB((b"\x00\x00\xff\xff" * 32 + b"\x00" * 128) * 2, "little")
_M5 = _FB(b"\x00\x00\x00\x00\xff\xff\xff\xff" * 32 + b"\x00" * 256, "little")
_SS = tuple(str(i).encode() for i in range(48))
_SP = tuple(s + b" " for s in _SS)
_GA = _GC = None
_GB = 0


def _tr(mt):
    t = ((mt >> 63) ^ mt) & _M0
    mt ^= t ^ (t << 63)
    t = ((mt >> 126) ^ mt) & _M1
    mt ^= t ^ (t << 126)
    t = ((mt >> 252) ^ mt) & _M2
    mt ^= t ^ (t << 252)
    t = ((mt >> 504) ^ mt) & _M3
    mt ^= t ^ (t << 504)
    t = ((mt >> 1008) ^ mt) & _M4
    mt ^= t ^ (t << 1008)
    t = ((mt >> 2016) ^ mt) & _M5
    return mt ^ t ^ (t << 2016)


def _exp(p, depth):
    global _GB
    a = _GA
    cp = _GC
    kmin = _GB - depth
    q = p
    if kmin == 1:
        c = q
        while c:
            lb = c & -c
            q ^= lb
            c &= cp[lb.bit_length()]
        if not q:
            return
        _GB = depth + 2
        kmin = 2
        c = q
        while c:
            lb = c & -c
            q ^= lb
            c &= cp[lb.bit_length()]
        if not q:
            return
    else:
        for _ in range(kmin):
            c = q
            while c:
                lb = c & -c
                q ^= lb
                c &= cp[lb.bit_length()]
            if not q:
                return
    nd = depth + 1
    cls = []
    while q:
        c = q
        cm = 0
        while c:
            lb = c & -c
            cm |= lb
            c &= cp[lb.bit_length()]
        q ^= cm
        cls.append(cm)
    av_p = p
    col = kmin + len(cls)
    while cls:
        if depth + col <= _GB:
            return
        cm = cls.pop()
        av_p ^= cm
        while cm:
            vb = cm & -cm
            cm ^= vb
            np = av_p & a[vb.bit_length()]
            if np & (np - 1) and nd + np.bit_count() > _GB:
                _exp(np, nd)
                if depth + col <= _GB:
                    return
        col -= 1


def solve_graph(n, m, adj):
    global _GA, _GC, _GB
    bits = _BITS
    deg = [a.bit_count() for a in adj]
    forced = 0
    alive = (1 << n) - 1
    rem_n = n
    cur = adj
    if max(deg) >= n - 2:
        chg = 1
        while chg and rem_n:
            chg = 0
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
                    chg = 1
        if not alive:
            return forced
        cur = [adj[v] & alive if alive & bits[v] else 0 for v in range(n)]
        deg = [a.bit_count() for a in cur]
        if not max(deg):
            return forced + 1

    ord0 = sorted(range(n), key=deg.__getitem__, reverse=True) if rem_n == n else sorted(
        (v for v in range(n) if alive & bits[v]), key=deg.__getitem__, reverse=True
    )
    cand = cur[ord0[0]]
    best = 1
    for u in ord0:
        if deg[u] < best:
            break
        if cand & bits[u]:
            best += 1
            cand &= cur[u]
            if not cand:
                break
    if best >= rem_n:
        return forced + best

    if deg[ord0[-1]] < best:
        dead = 0
        for v in reversed(ord0):
            if deg[v] < best:
                dead |= bits[v]
            else:
                break
        cd = deg[:]
        while dead:
            alive ^= dead
            if not alive:
                return forced + best
            nd = 0
            td = dead
            while td:
                lb = td & -td
                td ^= lb
                nb = cur[lb.bit_length() - 1] & alive
                while nb:
                    lb2 = nb & -nb
                    nb ^= lb2
                    u = lb2.bit_length() - 1
                    d = cd[u] - 1
                    cd[u] = d
                    if d < best:
                        nd |= lb2
            dead = nd
        k = alive.bit_count()
        if k <= best:
            return forced + best
        order = sorted((v for v in ord0 if alive & bits[v]), key=cd.__getitem__, reverse=True)
    else:
        k = rem_n
        order = ord0

    sh64 = _SH64
    mt = 0
    if k == rem_n:
        for i, o in enumerate(order):
            mt |= cur[o] << sh64[i]
    else:
        for i, o in enumerate(order):
            mt |= (cur[o] & alive) << sh64[i]
    mt = _tr(mt)
    full = (1 << k) - 1
    adj1 = [0] + [(mt >> sh64[o]) & full for o in order]
    _GA = adj1
    _GC = [0] + [full ^ adj1[i + 1] ^ bits[i] for i in range(k)]
    _GB = best
    _exp(full, 0)
    return forced + _GB


def solve_batch(raw):
    bits = _BITS
    lines = raw.splitlines()
    g = int(lines[0])
    pos = 1
    hdrs = []
    mn = 0
    tm = 0
    for _ in range(g):
        ns, ms = lines[pos].split()
        n = int(ns)
        m = int(ms)
        pos += 1
        end = pos + m
        mx = n * (n - 1) >> 1
        hdrs.append((n, m, mx, pos, end))
        if 38 <= m < mx - 1:
            if n > mn:
                mn = n
            tm += m
        pos = end

    use_tbl = mn and tm >= 2000
    if use_tbl:
        tbl = {}
        ss = _SS
        sp = _SP
        for u in range(mn):
            su = sp[u]
            bu = u << 6
            for v in range(u + 1, mn):
                tbl[su + ss[v]] = tbl[sp[v] + ss[u]] = 1 << (bu + v)
        sh = _SH64
        msk = (1 << mn) - 1

    out = []
    for n, m, mx, si, ei in hdrs:
        if m <= 2:
            out.append("1" if m == 0 else "2")
        elif m >= mx - 1:
            out.append(str(n if m == mx else n - 1))
        elif m < 38 or not use_tbl:
            adj = [0] * n
            for ln in lines[si:ei]:
                us, vs = ln.split()
                u = int(us)
                v = int(vs)
                adj[u] |= bits[v]
                adj[v] |= bits[u]
            out.append(str(solve_graph(n, m, adj)))
        else:
            mat = reduce(or_, _ig(*lines[si:ei])(tbl))
            mat |= _tr(mat)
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
            raw = _read(fd, 1 << 20)
            if len(raw) == 1 << 20:
                more = _read(fd, 1 << 20)
                while more:
                    raw += more
                    more = _read(fd, 1 << 20)
            ans = solve_batch(raw)
            fdo = _open(out_d + sep + fn[:-3] + ".out", O_WRONLY | O_CREAT | O_TRUNC | _OB, 0o644)
            _write(fdo, ans)
            break
    _exit(0)


if __name__ == "__main__":
    main()
