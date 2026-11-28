# Completion of reloids under composition

Peter Master (@pmaster), with OpenAI Codex · 28 November 2026

Victor Porton's Conjecture 1057 lists five assertions. The first three are false. The fourth and fifth hold for every pair of composable reloids. [Open Problem Garden question](https://www.openproblemgarden.org/op/decomposition_of_completions_of_reloids) · [Porton, *Algebraic General Topology*, vol. 1, §8.7, p. 199](https://crypto4ngo.org/binaries/volume-1.pdf)

## Definitions

A reloid from $A$ to $B$ is a filter of subsets of $A\times B$. The improper filter $\bot$ contains the empty set. Under the filter order, a finer filter lies below a coarser one. For $f:A\to B$ and $g:B\to C$, the reloid $g\circ f$ has as a filter base the ordinary relational composites $S\circ R$, with $R\in f$ and $S\in g$. A pair $(a,c)$ belongs to $S\circ R$ when some $b\in B$ satisfies $(a,b)\in R$ and $(b,c)\in S$. [Porton, vol. 1, §8.2, Definition 996](https://crypto4ngo.org/binaries/volume-1.pdf)

Write $R_a=\{b:(a,b)\in R\}$. Proposition 1047 identifies $\operatorname{Compl}f$ with the join of the restrictions of $f$ to individual source rows. Thus $T\in\operatorname{Compl}f$ exactly when, for every $a\in A$, there is an $R\in f$ for which $R_a\subseteq T_a$. Co-completion has the corresponding description on columns. These operations return the greatest complete or co-complete reloid below $f$, respectively. Consequently $f$ is complete exactly when $\operatorname{Compl}f=f$, and co-complete exactly when $\operatorname{CoCompl}f=f$. [Porton, vol. 1, §8.7, Definition 1044 and Proposition 1047](https://crypto4ngo.org/binaries/volume-1.pdf)

## Claims 1, 2 and 3

Let $U=\{*\}$. Take $f:\mathbb N\to U$ to be the cofinite filter on $\mathbb N\times U$ and $g:U\to U$ to be the identity reloid. On $U$ the diagonal is the whole square, so $g$ is the principal filter on $U\times U$ and is complete. Composing with $g$ leaves $f$ unchanged.

There is only one target column of $f$. Its column restriction is $f$ itself, so $\operatorname{CoCompl}f=f$. For each $a\in\mathbb N$, the complement of $\{(a,*)\}$ belongs to $f$ and has empty row at $a$. The row criterion therefore gives $\varnothing\in\operatorname{Compl}f$. It follows that $\operatorname{Compl}f=\bot$ and $f\ne\bot$.

1. The left side of identity 1 is $\operatorname{Compl}(g\circ f)=\bot$. The right side is $(\operatorname{Compl}g)\circ f=f$. The hypothesis that $f$ is co-complete holds.
2. Transpose the example. Let $f':U\to\mathbb N$ be the cofinite filter on $U\times\mathbb N$ and let $g':U\to U$ be the identity. Then $f'$ is complete and $\operatorname{CoCompl}f'=\bot$. In Porton's original argument order, $\operatorname{CoCompl}(f'\circ g')=\bot$ and $f'\circ\operatorname{CoCompl}g'=f'$.
3. In the original example the three expressions of identity 3, in their printed order, are $f,\bot,f$. Both adjacent equalities fail.

## Claims 4 and 5

Fix a source point $a$ and consider a set $T$ in $\operatorname{Compl}(g\circ\operatorname{Compl} f)$. By the row criterion there are $R\in\operatorname{Compl} f$ and $S\in g$ with $(S\circ R)_a\subseteq T_a$. Choose $R'\in f$ with $R'_a\subseteq R_a$. Any witness $b$ for $(a,c)\in S\circ R'$ is also a witness for $(a,c)\in S\circ R$. Hence $(S\circ R')_a\subseteq T_a$. Doing this for each $a$ gives $T\in\operatorname{Compl}(g\circ f)$.

Conversely, every $R\in f$ belongs to $\operatorname{Compl} f$ by taking $R$ as the witness on every row. This gives the reverse inclusion and proves identity 4. The same proof on target columns replaces $S\in\operatorname{CoCompl}g$ by an $S'\in g$ on the specified column. It proves identity 5.

[Complete Lean proof](../../proofs/opg-decomposition-of-completions-of-reloids.lean) · [Formal statement](../../statements/opg-decomposition-of-completions-of-reloids.lean).
