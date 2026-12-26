# The ninth forward differences of the strict partition counts never vanish

## Original statement

Is the ninth forward difference of the strict partition counts nonzero at every input? Equivalently, is

$$D_9(m)\ne 0\quad\text{for every integer }m\ge 0\,?$$

## Source or original work

Gus Wiseman posed the ninth-order question in December 2024. In December 2026 ckpxgfnksd-max reported a negative answer to the existence question, combining exact computation with a tail estimate based on Dong and Ji. The target states that answer as nonvanishing.

## Definitions and assumptions

Let $q(m)$ count partitions of a nonnegative integer $m$ into distinct positive parts, ignoring order. Count the empty partition once, so $q(0)=1$. Define integer forward differences by

$$D_0(m)=q(m),\qquad D_{r+1}(m)=D_r(m+1)-D_r(m).$$

Position one in a row corresponds to $m=0$.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Zeros in forward differences of the strict partition numbers

https://raw.githubusercontent.com/oeis/oeisdata/539e9c691cf8155b3c1aee211f57bd15f6acab75/seq/A377/A377285.seq

Paper 6b2fa5a6261a73f3bc59f867 / 7 / root

SHA-256: 1fded23d89f0f99616eb883c9f154caf2449a93450ac9d617310cebdc65841c9

Gus Wiseman, OEIS A377285, revision twenty-six, lines three and four, Wiseman’s question about the ninth differences.

%N A377285 Position of first 0 in the n-th differences of the strict partition numbers A000009, or 0 if 0 does not appear.
%C A377285 Open problem: Do the 9th differences of the strict integer partition numbers contain a zero? If so, we must have a(9) > 10^5.
