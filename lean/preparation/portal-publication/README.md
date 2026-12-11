# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Does a cover by relative idempotents and nilpotents force relative Booleanity?

## Original statement

    Let $R$ be a commutative ring with identity and let $S$ be a multiplicative subset of $R$. Define the sets of $S$-idempotent and $S$-nilpotent elements by
    
    $$S\text{-}\operatorname{idem}(R)=\{a\in R:\exists s\in S,\ sa=a^2\},$$
    $$S\text{-}\operatorname{nil}(R)=\{a\in R:\exists s\in S,\ \exists n\in\mathbb{N},\ n\ge 1,\ sa^n=0\}.$$
    
    A ring is $S$-Boolean if every element is $S$-idempotent. Suppose
    
    $$R=S\text{-}\operatorname{idem}(R)\cup S\text{-}\operatorname{nil}(R).$$
    
    Must $R$ be an $S$-Boolean ring? In other words, does the covering hypothesis imply that for every $a\in R$ there exists $s\in S$ such that $sa=a^2$?

## Source or original work

    Driss Bennis, Ayoub Bouziri, Shiv Datt Kumar, and Tushar Singh, On the S-version of some special elements in commutative rings, arXiv:2603.18890v1 (19 March 2026), DOI 10.48550/arXiv.2603.18890. Section Three, page fifteen (printed and PDF), the question in the paragraph immediately following Proposition Three dot Ten.

## Definitions and assumptions

    Quantify over every commutative ring $R$ with identity and every multiplicative submonoid $S\subseteq R$ (so $1\in S$). For each element the covering hypothesis allows an idempotence witness in $S$ or a nilpotence witness in $S$ together with a positive integer exponent. The witnesses may depend on that element. The question is the general implication stated after the proposition, with no restriction on the units contained in $S$.
