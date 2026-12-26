# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The ninth forward differences of the strict partition counts never vanish

## Original statement

    Is the ninth forward difference of the strict partition counts nonzero at every input? Equivalently, is
    
    $$D_9(m)\ne 0\quad\text{for every integer }m\ge 0\,?$$

## Source or original work

    Gus Wiseman posed the ninth-order question in December 2024. In December 2026 ckpxgfnksd-max reported a negative answer to the existence question, combining exact computation with a tail estimate based on Dong and Ji. The target states that answer as nonvanishing.

## Definitions and assumptions

    Let $q(m)$ count partitions of a nonnegative integer $m$ into distinct positive parts, ignoring order. Count the empty partition once, so $q(0)=1$. Define integer forward differences by
    
    $$D_0(m)=q(m),\qquad D_{r+1}(m)=D_r(m+1)-D_r(m).$$
    
    Position one in a row corresponds to $m=0$.
