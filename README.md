# Residue classes for double twin prime eye widths

## Original statement

If $k\ge 5$ and the smaller center exceeds $k+5$, then $k$ is congruent to one of $1,5,11,19,25,29$ modulo $30$.

## Source or original work

Li Jingtao, OEIS A401812, revision thirty-two, November 2026.

## Definitions and assumptions

For a width $k$, each center has prime neighbors at offsets $-1$, $1$, $-k$ and $k$. The larger center has offset $k+1$ or $k-1$ from the smaller.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Double twin prime eye widths in OEIS A401812

https://raw.githubusercontent.com/oeis/oeisdata/a127d46de33c653c365bc87c6eea87620fd4dba7/seq/A401/A401812.seq

File SHA-256: 5daedf784a806eba3b0e21325c1e6df001e1594b7fe4d7fb71aa82cde13d7024

Comments, congruence classes for large centers, lines 9 and 10

%C A401812 By modular covering arguments for prime constellations, for sufficiently large n_1, k cannot be a multiple of 3, nor can k be congruent to 2 or 3 modulo 5. Otherwise, at least one of the required numbers would be forced to be divisible by a prime.
%C A401812 Combining these conditions with the requirement that k is odd, the Chinese Remainder Theorem dictates that valid column widths must be congruent to 1, 5, 11, 19, 25, or 29 modulo 30.
