# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The boundary effect in circular and linear parking with multiple choices

## Original statement

    Characterize the circular preferences, conditioned on vacancy $j$, whose ordered tuples and parking trajectories avoid crossing $j$. To cut the circle, give $j$ rank zero and label its successive clockwise neighbours $1,\ldots,n$. A tuple avoids the cut when all its choices have positive and strictly increasing ranks. A fallback sweep avoids the cut when it does not visit rank zero. Show that, in the conditioned family, the tuple condition already guarantees the sweep condition.
    
    Show that cutting at $j$ bijects this family with the successful linear preferences in which each row $(a_1,\ldots,a_s)$ satisfies $a_s+d\le a_1+m$. The inverse takes each linear position $r$ to $j+r$ modulo $m$. Under this correspondence every actual landing position is preserved in cut coordinates.
    
    Quantify the effect by giving the count of the noncrossing family and comparing it with both the full conditioned circular count and the ordinary successful linear count. For an explicit finite formula, let $\pi$ run over permutations of the linear spots, viewed as landing orders. Before car $i$ parks in this order, let $O_i=\{\pi(k):1\le k<i\}$. Count the increasing rows $a=(a_1,\ldots,a_s)$ with gaps at least $d$ that satisfy either of these conditions.
    
    - The row contains $\pi(i)$, and every row entry less than $\pi(i)$ belongs to $O_i$.
    - Every entry of the row belongs to $O_i$, and $a_s\le\pi(i)$ with every position from $a_s$ through $\pi(i)-1$ in $O_i$.
    
    Let $W_i(\pi)$ be the number of such rows and $W_i^{\mathrm{cut}}(\pi)$ be the number with the additional return-gap inequality $a_s+d\le a_1+m$. Show that the ordinary linear count is $L=\sum_\pi\prod_{i=1}^n W_i(\pi)$ and the noncrossing count is $B=\sum_\pi\prod_{i=1}^n W_i^{\mathrm{cut}}(\pi)$. The paper gives the full conditioned circular count $C=m^{n-1}\binom{m-sd+s-1}{s-1}^{\,n}$ when $m\ge sd$, and $C=0$ otherwise. The two comparisons are $C-B$ for the conditioned preferences discarded by the cut and $C-L$ for the difference from the ordinary linear model. In the example $n=3$, $s=2$, $d=1$, recover $C=432$ and $B=L=24$.

## Source or original work

    Open Problem Two on page four of the preprint by Asma Recioui, Hacène Belbachir and Abdelhakim AitZai. The introduction and the two definitions in Section Two describe the models. Theorem One in Section Three gives the conditioned circular count.

## Definitions and assumptions

    Let $n,s,d$ be positive integers and put $m=n+1$. There are $n$ cars in arrival order and $m$ circular spots labelled by $\mathbb Z/m\mathbb Z$. Each circular tuple consists of $s$ ordered choices with clockwise gaps $k_1,\ldots,k_{s-1}\ge d$ and $\sum_{t=1}^{s-1}k_t+d\le m$. The last inequality gives the return gap from the last choice to the first. The cars test their choices in order. If all choices are occupied, the car searches clockwise from its last choice for the first free spot. Every circular run parks all cars and leaves a unique vacancy $E$. Fix any circular spot $j$ and condition on $E=j$.
    
    On the linear street the spots are $1,\ldots,n$. The choices in each tuple are increasing, with consecutive gaps at least $d$. The same priority rule applies, followed by a forward search from the last choice, stopping at the right endpoint of the street. A linear preference is successful when all cars park.
