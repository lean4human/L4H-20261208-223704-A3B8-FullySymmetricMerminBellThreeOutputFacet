# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Grandjean et al.’s fully symmetric Mermin–Bell facet for three outputs

## Original statement

    The authors ask whether a fully party-permutation-symmetric, facet-defining generalization of the tripartite Mermin–Bell inequality exists for more outputs. For three outputs they give the candidate in Eq. (18). Let $[t]_3$ mean the least nonnegative residue modulo three and set
    
    $$
    \begin{aligned}
    f_0(t)&=-3[t]_3-2[t+1]_3,\\
    f_1(t)&=[t]_3+[t+1]_3,\\
    f_2(t)&=[t]_3,\\
    f_3(t)&=[t]_3+[t+1]_3,\\
    F(p)&=\sum_{x,y,z\in\{1,2\}}\sum_{a,b,c=0}^{2}
     f_{x+y+z-3}(a+b+c)p(a,b,c\mid x,y,z).
    \end{aligned}
    $$
    
    The sum includes all distinct party permutations, so the functional is invariant under arbitrary permutations of the three parties and uses only the sum of their outcomes modulo three. The analogous binary expression reduces to Mermin–Bell by relabelling. Does $F(p)\ge 2$ define a facet of the full three-output local polytope $\mathcal L_3$? Prove validity on all of $\mathcal L_3$, that its equality face is nonempty and proper, and the affine dimension identity
    
    $$
    \dim\operatorname{aff}\mathcal F+1=\dim\operatorname{aff}\mathcal L_3,
    \qquad \mathcal F=\{p\in\mathcal L_3:F(p)=2\}.
    $$

## Source or original work

    Basile Grandjean, Yeong-Cherng Liang, Jean-Daniel Bancal, Nicolas Brunner, and Nicolas Gisin, Bell inequalities for three systems and arbitrarily many measurement outcomes, Phys. Rev. A 85, 052113 (2012), DOI 10.1103/PhysRevA.85.052113, arXiv:1204.3829v2 (17 May 2012). §IV, p. 4, first paragraph and Eq. (18), K=3; see Appendix A, p. 5, for the ternary facet enumeration. Original question: “Given that inequality (1) is only symmetrical with respect to cyclic permutations of parties, one may wonder whether there exists a more symmetrical generalization of the tripartite Mermin-Bell inequality to more outputs that still preserves the facet-defining property.”

## Definitions and assumptions

    Alice, Bob and Charlie each have two settings numbered $1,2$, and the outcome of each setting belongs to $\{0,1,2\}$. A local behaviour is a convex combination of deterministic joint conditional probability tables. For a deterministic strategy $s$ assigning all six outputs $A_1,A_2,B_1,B_2,C_1,C_2$, the table is $p_s(a,b,c\mid x,y,z)=\mathbf 1_{\{A_x=a,B_y=b,C_z=c\}}$. Let $\mathcal L_3=\operatorname{conv}\{p_s\}$ in $\mathbb R^{216}$, the full space of conditional probability tables.
