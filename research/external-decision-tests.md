# Testing whether external validity is attainable

Write \(V=\mathrm{Val}_{\rm M}\) for the intersection of all attainable boxed theories. Unlike the [ideal-frame upper bound](stacked-singletons.md), the following criterion tests \(V\) itself. **It does not decide whether \(V\) is attainable.**

## An exact two-part criterion

**Theorem.** \(V\) is attainable if and only if both conditions hold:

1. **Joint omission of pairs.** Whenever \(A,B\notin V\), some attainable theory omits both \(A\) and \(B\).
2. **Stable failures.** For every \(A\notin V\), there are one atomic assignment \(a\), one substitution \(\sigma\), and a finite set \(N\subseteq V^{\mathrm c}\) such that
   \[
     v_{\Gamma,a}(\sigma A)=0
   \]
   for every attainable theory \(\Gamma\) omitting all of \(N\).

Here \(v_{\Gamma,a}\) uses \(a\) on atoms, classical truth tables, and \(v_{\Gamma,a}(\Box B)=1\) iff \(B\in\Gamma\). Condition 1 guarantees that the theories quantified over in condition 2 exist, even after adjoining finitely many further omissions. In condition 2, \(\sigma\) and \(a\) must work throughout one such neighborhood, not separately for each theory.

**Proof.** By the [finite joint omission theorem](../McKinsey/JointOmission.lean), \(V\subseteq\mathcal M(V)\) is equivalent to joint omission for all finite sets. Pairs suffice: if the members of a finite set \(S\) are omitted together, \(\bigvee_{C\in S}\Box C\) is outside \(V\). Apply the pair condition to this disjunction and the next formula. In a fixed theory the disjunction belongs precisely when some \(C\in S\) belongs ([boxed-panel lemma](../McKinsey/FiniteIntersections.lean)). Induction gives the claim.

For the reverse inclusion assume joint omission. For fixed \(a,\sigma\), evaluation of \(\sigma A\) depends on \(\Gamma\) only through its finite set \(S\) of outermost box bodies. If \(v_{V,a}(\sigma A)=0\), the same evaluation fails in every attainable theory omitting \(S\setminus V\): membership then agrees on \(S\). Conversely, given condition 2's witness, use joint omission on \(N\cup(S\setminus V)\). Its theory both falsifies this instance and agrees with \(V\) on its support, so \(v_{V,a}(\sigma A)=0\). Thus, for \(A\notin V\), a stable failure is equivalent to \(A\notin\mathcal M(V)\). The two conditions together give exactly \(\mathcal M(V)=V\).

## How to use the criterion

- **A two-formula negative certificate:** exhibit \(A,B\) each omitted by some attainable theory, and prove \(\Box A\lor\Box B\in V\). That last statement must hold across *all* attainable theories. The formulas can be renamed to use disjoint variables: injective renaming of each formula separately preserves and reflects its membership in each substitution-closed theory. At least one of the pair must belong to the attainable ideal-frame theory \(I\), since otherwise \(I\) itself omits both. A separator that distinguishes \(I\) from an older upper bound does not supply such a certificate.
- **A sufficient uniformity target for a positive answer:** assuming condition 1, it suffices that each \(A\notin V\) have a finite menu of candidate pairs \((a_i,\sigma_i)\) such that, for every finite \(K\subseteq V^{\mathrm c}\), some attainable theory omitting \(K\) falsifies \(\sigma_i A\) at \(a_i\) for at least one index. Choose \(K\) to contain all the candidates' nonvalid outer box bodies. Then the successful candidate also fails at \(V\) and is stable by the proof above. Conversely, if \(V\) is attainable, one stable pair suffices. Mere falsifiability with a different, unrestricted candidate at every individual theory does not establish this uniformity.

## Three classes of single-premise rules that cannot refute structural completeness

Call \(A/B\) admissible at \(V\) if every substitution that puts \(A\) in \(V\) puts \(B\) in \(V\). The following exclusions do **not** assume that \(V\) is attainable:

- **Passive premises.** \(A\) has a \(V\)-unifier exactly when its Boolean truth table after erasing every box has a satisfying row (use the corresponding truth-constant substitution). If there is no such row, \(\neg\Box A\in V\), so \(\Box A\to\Box B\in V\) for every conclusion \(B\).
- **Premises with an all-false escape.** Suppose \(A\) holds at any point where all local atoms are false, irrespective of the accessible model. Substitute \(\Box A\wedge p\) for every atom \(p\). In the \(\Box A\)-region this substitution changes no truth value anywhere below the point; outside, every substituted atom is locally false. The substitution therefore unifies \(A\), and any admissible \(A/B\) gives \(\Box A\to\Box B\in V\). This covers the [stack separator \(\Theta\)](stacked-singletons.md), whose positive cycle guard includes a flag atom.
- **The Grzegorczyk premise \(G(p)\).** The same substitution also unifies this premise, by a separate argument: put \(R=p\wedge\Box G(p)\). For \(G(R)=\Box(\Box(R\to\Box R)\to R)\to R\) to fail at \(x\), some \(y\) accessible from \(x\) must satisfy \(R\) and see a \(z\) with \(\neg R\). But \(R(y)\) makes \(G(p)\) true throughout that cone and \(R\) there agrees with \(p\). Hence \(G(R)\) holds at \(z\); its boxed antecedent is inherited from \(x\), so \(R(z)\), a contradiction. Every admissible rule with premise \(G(p)\) is therefore derivable in the same boxed-implication sense. This is not the claim \(G(p)\in V\).

## Verification

[DecisionTests.lean](DecisionTests.lean) proves the criterion and all three rule exclusions. From a built checkout run `lake env lean research/DecisionTests.lean`. The declarations are in `McKinsey.ExternalDecision`: `forward_iff_binary`, `stable_iff_not_meta`, `fixed_iff_pair_and_stable`, `unifiable_iff_row`, `passive_refutation`, `escape_rules_derive`, `guarded_cycle_escape`, and `grz_rules_derive`. The finite-menu observation and the disjoint-variable remark are elementary applications in prose. No part of this note asserts either joint omission of all pairs or stable failure for every nonvalid formula.
