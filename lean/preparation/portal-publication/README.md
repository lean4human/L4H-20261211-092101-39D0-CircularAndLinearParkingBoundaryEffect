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

## Source attribution

Authors: Asma Recioui, Hacène Belbachir, Abdelhakim AitZai

Location: Section Five, Open Problem Two, page four

Recioui, Belbachir and AitZai posed the boundary question, proved the count with a prescribed circular vacancy, and reported the linear enumeration in the three-car example.

Previous manuscript commit: `cbf24fee7477be31b9124bf5d9553cdfaaec8e8c`

## 中文题面

刻画在空位为 $j$ 的圆周配置中，有序选择元组和停车轨迹都不跨越 $j$ 的配置。沿 $j$ 切开圆周，将 $j$ 编为零，并沿顺时针方向把其余车位依次编为 $1,\ldots,n$。若一个元组的各选择编号均为正且严格递增，则该元组不跨越切口。若从末选出发的补充搜索没有经过零号位，则该搜索不跨越切口。证明在指定空位的配置中，元组条件已经保证搜索条件。

证明沿 $j$ 切开给出上述配置与一类成功线形配置的双射，其中每辆车的元组 $(a_1,\ldots,a_s)$ 都满足 $a_s+d\le a_1+m$。逆映射把线形车位 $r$ 送到模 $m$ 的 $j+r$。在切开后的编号中，这一对应保持每辆车的实际停车位置。

求不跨越切口的配置数，并将其与指定空位的全体圆周配置数、通常的成功线形配置数比较。为给出显式有限求和式，令 $\pi$ 遍历线形车位的排列，将其视为各车停车位置的顺序。记第 $i$ 辆车停车前的占用集合为 $O_i=\{\pi(k):1\le k<i\}$。对每辆车，计数相邻间距至少为 $d$ 且满足下列任一条件的递增元组 $a=(a_1,\ldots,a_s)$。

- 元组含有 $\pi(i)$，并且所有小于 $\pi(i)$ 的元组元素都属于 $O_i$。
- 元组的全部元素都属于 $O_i$，且 $a_s\le\pi(i)$，从 $a_s$ 到 $\pi(i)-1$ 的所有车位都属于 $O_i$。

记这种元组的数目为 $W_i(\pi)$，再记其中满足回程间距不等式 $a_s+d\le a_1+m$ 的元组数为 $W_i^{\mathrm{cut}}(\pi)$。证明通常的线形配置数为 $L=\sum_\pi\prod_{i=1}^n W_i(\pi)$，不跨越切口的配置数为 $B=\sum_\pi\prod_{i=1}^n W_i^{\mathrm{cut}}(\pi)$。由论文的计数，当 $m\ge sd$ 时，指定空位的全体圆周配置数为 $C=m^{n-1}\binom{m-sd+s-1}{s-1}^{\,n}$，其余情形下 $C=0$。因此 $C-B$ 是切开时排除的圆周配置数，$C-L$ 是与通常的线形模型的计数之差。对论文中的 $n=3$、$s=2$、$d=1$，复核 $C=432$ 及 $B=L=24$。
