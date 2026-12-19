# 64-Graph Max-Clique Blitz Solver (`algo-max-clique-v2`)

[![Competition](https://make.fun/badge/u-tidy-panda-57-1115-64-graph-max-clique-blitz-c2e559b0.svg)](https://make.fun/competitions/u-tidy-panda-57-1115-64-graph-max-clique-blitz-c2e559b0)
[![Rank](https://make.fun/badge/u-tidy-panda-57-1115-64-graph-max-clique-blitz-c2e559b0/Past-Tang/algo-max-clique-v2/rank.svg)](https://make.fun/competitions/u-tidy-panda-57-1115-64-graph-max-clique-blitz-c2e559b0)
[![Reward](https://make.fun/badge/u-tidy-panda-57-1115-64-graph-max-clique-blitz-c2e559b0/Past-Tang/algo-max-clique-v2/reward.svg)](https://make.fun/competitions/u-tidy-panda-57-1115-64-graph-max-clique-blitz-c2e559b0)

Exact maximum clique solver in pure Python 3.13 (`main.py`) for [make.fun](https://make.fun/competitions/u-tidy-panda-57-1115-64-graph-max-clique-blitz-c2e559b0).

## Architecture

- **Zero-Import Cold-Start & Exact-Size Raw FD I/O**: Uses built-in `posix`/`nt` file descriptors (`fstat` exact byte reads, `gc.disable()`, and direct `_exit(0)`) with compact AST and zero `.py` stdlib imports.
- **6-Step SWAR $P A P^T$ Bit-Matrix Transpose Relabeling**: Relabels the $k$-core adjacency matrix into exact degree-descending bitboard order in $O(\log 64) = 6$ parallel delta-swap bit operations, eliminating Python-level first-fit coloring loops.
- **Hybrid Bit-Parallel BBMC + Small-Subgraph BK-Pivot**: Combines bit-parallel greedy independent-set coloring bounds on large subproblems with two-sample Bron-Kerbosch pivot branching on small subgraphs.
