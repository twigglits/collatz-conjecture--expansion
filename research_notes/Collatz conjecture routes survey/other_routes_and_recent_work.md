# Collatz conjecture: routes other than Tao 2019 almost-all and Diophantine digits of powers (state as of 1 December 2026)

Method note: web search and fetch only, math terms only. Several PDFs (Lagarias overview, Krasikov-Lagarias, Tao 2019 PDF) came back as undecodable binary, so some claims rest on search snippets or secondary summaries; these are flagged. Credibility tags: [R] refereed journal, [P] reputable preprint or survey, [U] unrefereed or unverified.

## Cycles: Steiner, Eliahou, Simons-de Weger, Hercher, and what exclusion of all cycles requires

### Takeaway
Best refereed result: any nontrivial cycle has m >= 92 local minima (Hercher, J. Integer Sequences 2023), and (via Eliahou-type continued-fraction arguments plus verification) more than about 1.375e11 odd steps is reachable once verification passes 3*2^69. No improvement beyond Hercher found for 2023-2026. Excluding all cycles needs a quantitative separation of powers of 2 and 3 of transcendence type (Tao), which is far beyond current Baker-type bounds.

### Cited Findings
- Hercher, "There are no Collatz m-Cycles with m <= 91", J. Integer Sequences 26 (2023), Art. 23.3.5. Statement: no nontrivial cycle with m <= 91 local minima, so m >= 92. Prior: Simons and de Weger m >= 76, raised to m >= 83 by newer verification bounds. [R] — [JIS page](https://www.cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.html); [arXiv 2201.00406](https://arxiv.org/abs/2201.00406) (v1 Jan 2022, v3 Apr 2023)
- A corrigendum exists on the journal site correcting an inequality in the proof of Theorem 21; I did not read it, so its effect on the main theorem is unchecked. [R] — [corrigendum](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/corrigendum.pdf) (found in search listing only)
- Method, from the arXiv HTML: uses verification bound X0 = 704*2^60 (Barina, as then known). Bounds the ratio (K+L)/K between delta = log 3/log 2 and delta + c/X0 (Theorems 16, 21, 27), then continued fractions (Lemma 22) force K (number of odd steps) large. Iterates with the Simons-de Weger upper bound K < 1.4784 m delta^m < 2.2e20 for m <= 91 to reach a contradiction (K > 7.94e21). Hercher's own route does NOT use Rhin, Laurent-Mignotte-Nesterenko or Matveev constants; the linear-forms input is inherited through Simons-de Weger's K > 7e11 starting value. — [ar5iv 2201.00406](https://ar5iv.labs.arxiv.org/html/2201.00406)
- Hercher shows that to get K >= 1.375e11 it suffices to verify all n <= 3*2^69 (1536*2^60), cutting the verification range by nearly 60%. Computation: C++ residue-class program, about five weeks on 8-core i9; companion SageMath notebook. — [JIS page](https://www.cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.html); [ar5iv](https://ar5iv.labs.arxiv.org/html/2201.00406)
- Hercher and Puchert: K > 7.2e10 independent of m (as cited by Hercher). — [ar5iv](https://ar5iv.labs.arxiv.org/html/2201.00406)
- Eliahou, "The 3x+1 problem: new lower bounds on nontrivial cycle lengths", Discrete Math. 118 (1993) 45-56: any nontrivial cycle has at least 17,087,915 elements; uses continued fractions of log2 3 to get a one-sided Diophantine approximation; for min > 2^40 the length has the form 301994a + 17087915b + 85137581c with b > 0 (review record). [R] — [Geneva archive](https://archive-ouverte.unige.ch/unige:12087); [MaRDI review](https://portal.mardi4nfdi.de/entity/Q685592)
- Simons and de Weger, "Theoretical and computational bounds for m-cycles of the 3n+1 problem", Acta Arith. 117 (2005) 51-70, MR 2005h:11049: no m-cycles for small m (68 per the brief; later extended to m >= 76 per Hercher and 69-74 per Lagarias's bibliography); sharp results rely on a transcendence result of Rhin plus extensive computation. Finiteness of the number of m-cycles for each m was shown by Brox (2000). [R] — [Lagarias bibliography II](https://arxiv.org/pdf/math/0608208); [Hercher arXiv v2](https://arxiv.org/pdf/2201.00406v2)
- Tao (2011 blog, secondary relay): Garner's result "any non-trivial periodic orbit has length at least 105,000", Steiner for 1-cycles, Simons-de Weger for m-cycles (blog relays m <= 63; this is out of date or a relay error relative to 68/76, treat as unreliable). Tao uses Baker to get 2^a - 3^k >> 2^a / a^C, and argues a proof "must either use existing results in transcendence theory, or else must contribute a new method", and that "it does not seem that methods from transcendence theory will be sufficient to control" the general exponent-tuple sums. Conditional on the weak conjecture, he derives 2^a - 3^k >> k and then (1+eps)^k, i.e. exponential separation would be needed. [P, blog] — [Tao 2011](https://terrytao.wordpress.com/2011/08/25/the-collatz-conjecture-littlewood-offord-theory-and-powers-of-2-and-3/)
- Knight, "Collatz high cycles do not exist", Discrete Mathematics 349(3), Art. 114812, March 2026 (DOI 10.1016/j.disc.2025.114812). I could not retrieve the abstract; the secondary site renaissancemachine.ai only says "high cycles cannot exist". Definition of "high cycle" not verified. [R, content unverified] — [Crossref](https://api.crossref.org/works/10.1016/j.disc.2025.114812); [bib entry](https://researchr.org/publication/Knight26/bibtex)
- Lean Zulip Feb 2026 (E. Merle): conditional Lean 4 proof of no nontrivial Syracuse cycle assuming Baker/Matveev linear forms, Barina 2^71, and a continued-fraction hypothesis; planned revision claims only no cycles with k <= 1322 odd steps. Gouezel said the CF hypothesis was not faithful to Simons-de Weger. [U, community discussion] — [Zulip thread](https://leanprover-community.github.io/archive/stream/113488-general/topic/Conditional.20no-cycle.20proof.20for.20Collatz.20.E2.80.94.20feedback.20welcome.html)
- Zenodo/Cambridge Open Engage items claiming cycle exclusion (2025-2026) exist; none refereed; one arXiv Jan 2026 meta-result argues non-existence of integer cycles cannot be proved by algebraic manipulation of the cycle equation alone (2-adic obstruction to Presburger-definable characterisations). [U] — [search listing](https://zenodo.org/records/19039376), [arXiv 2601.12772](https://arxiv.org/pdf/2601.12772) (title and content not verified)

### Inferences
- Cycle-length bounds scale with the verification bound X0 only through the term delta + c/X0, so each doubling of X0 buys little; the m >= 92 step came mostly from Hercher's reorganisation, not hardware. Moving from 2^69-ish to 2^71 or 2^72 should give a modest further increase in m (not computed here).
- A cycle exclusion would need a lower bound for |2^S - 3^k| of size well above what Baker-type bounds give (Tao: exponential in k), or a structural argument not based on separation. No refereed 2023-2026 work found that does either.

### Gaps
- Exact numerical value of the best-known lower bound on cycle length K after verification to 2^71 (not found; Hercher's table was not read in full).
- Knight 2026 abstract and definition of "high cycle" not retrieved.
- Simons-de Weger abstract itself and the precise m bounds in their separate papers not retrieved.
- Content of Hercher's corrigendum not read.

## Computational verification

### Takeaway
Refereed record: all n < 2^71 reach 1 (Barina, J. Supercomputing 81(7), art. 810, 2 May 2025). Unrefereed/secondary reports mention a slight extension to 2075*2^60 (about 2^71.02) in 2026. Angeltveit (arXiv Feb 2026) offers an algorithm 50-100 times faster but has only run to 2^60.

### Cited Findings
- Barina, "Improved verification limit for the convergence of the Collatz conjecture", J. Supercomputing 81(7), art. 810, online 2 May 2025: verified up to 2^71, best GPU version 1,335 times faster than the baseline, thousands of parallel workers on European supercomputers, four new path records. [R] — [Crossref](https://api.crossref.org/works/10.1007%2FS11227-025-07337-0); [Springer](https://link.springer.com/article/10.1007/s11227-025-07337-0)
- Progression per blog table cited by search tool: 2^68 (2021 verification project end), 2^69 (Oct 2021), 2^70 (Sep 2023), 1.5*2^70 (Nov 2023), 2^71 (Jan 2025). Hercher notes Barina's search needed over 27 months to reach 2^69. [secondary] — [Hercher ar5iv](https://ar5iv.labs.arxiv.org/html/2201.00406); [search result summary, blog not directly fetched]
- MathWorld lists "2075*2^60 (about 2^71.02), Barina (2026, dated Sep. 6, 2026 in the references)" as the latest record. I found no primary source (paper or project page) confirming it; the project site (pcbarina.fit.vutbr.cz) was unreachable. [U] — [MathWorld](https://mathworld.wolfram.com/CollatzConjecture.html)
- Angeltveit, "An improved algorithm for checking the Collatz Conjecture for all n < 2^N", arXiv 2602.10466, 11 Feb 2026 (ANU): claims cost for 2^(N+1) is under twice that for 2^N; four sieves (Descent, mod 9 Preimage, Path-Merging, Odd-Even-Even); Rust CPU and CUDA/OpenCL GPU versions; actually ran GPU only up to 2^60 (24.4 h); estimates 2^72 would take 1-8 GPU-years; sets 2^75 as modest goal and hopes to report N >= 72 later. Claims ~50x faster than Barina at 2^60, ~100x at 2^72 (extrapolation). A secondary site says "toward 2^77"; not supported by the paper summary. [P] — [arXiv HTML](https://arxiv.org/html/2602.10466)
- Consequence for cycles: see Hercher; verification enters through K bounds. Merle's Lean project takes Barina 2^71 as a hypothesis. — [Zulip](https://leanprover-community.github.io/archive/stream/113488-general/topic/Conditional.20no-cycle.20proof.20for.20Collatz.20.E2.80.94.20feedback.20welcome.html)
- Related but different: a Feb 2025 arXiv paper verifies billion-digit random starting values (not a bound). [P] — [arXiv 2502.16743](https://arxiv.org/pdf/2502.16743)

### Inferences
- A verified bound below 2^72 will be the state of the art until Angeltveit or Barina publish; reaching 2^75 is plausible within a few years of GPU time but gives only marginal cycle-bound gains.
- Computational verification cannot ever prove the conjecture; it can only rule out small counterexamples and tighten cycle bounds logarithmically.

### Gaps
- Primary confirmation of any bound above 2^71 (the 2075*2^60 figure).
- Whether Barina or others updated the cycle-length lower bound after 2^71.

## Divergent orbits and unconditional restrictions

### Takeaway
No unconditional theorem excludes divergent trajectories. Unconditional results are density-type: Terras (natural density, finite stopping time), Krasikov-Lagarias (>= x^0.84 reach 1), Tao (log density, orbits go below any f(N) -> infinity). I found no refereed result on growth rates or structure of a hypothetical divergent orbit for the 3x+1 map.

### Cited Findings
- Terras (1976, 1979): stopping-time sets have natural density F(k) with F(k) -> 1, so almost all n have finite stopping time; Lagarias (1985): 1 - F(k) <= 2^(-eta k), eta approx 0.05004. Tao (2022): for any f(N) -> infinity, almost all orbits (log density) drop below f(N); "does not prove that every orbit reaches 1". [R] — [MathWorld](https://mathworld.wolfram.com/CollatzConjecture.html)
- Tao: for all N is "out of reach of current techniques"; current methods give only "local-in-time" control; needs an "(almost) global-in-time" result; the conjecture is "basically at least as difficult as Baker's theorem". [P, blog] — [Tao 2019](https://terrytao.wordpress.com/2019/09/10/almost-all-collatz-orbits-attain-almost-bounded-values/)
- Stochastic models (Lagarias-Weiss 1992; Kontorovich-Lagarias 2010, AMS book "The Ultimate Challenge", pp. 131-188) predict no divergent trajectories for 3x+1, a maximum stopping time of about 41.677647 log n, and divergence of almost all 5x+1 orbits; yet it remains unproved that even one 5x+1 orbit diverges. [R, book chapter] — [arXiv 0910.1944](https://arxiv.org/abs/0910.1944)
- Divergence-density results exist for generalised maps on lattices of rank >= 2 (Kionke), not for 3x+1. [P] — [search listing](https://arxiv.org/pdf/1511.05893)
- 2026 arXiv 2611.14569 ("Divergent Trajectories in the 3x+1 Problem and an S-Units Equation") studies the density of a hypothetical divergent trajectory; contents not read. [U] — [arXiv listing](https://arxiv.org/pdf/2611.14569)

### Inferences
- The 5x+1 divergence open problem shows the gap between heuristics and proofs: even a conjecturally abundant phenomenon has no proven instance. Excluding divergence for 3x+1 is the harder, global half, and sits behind no known technique.

### Gaps
- Lagarias's survey statements on conditional equivalences (for example, relations to cycle exclusion or to the trajectory structure of related maps) could not be read (PDF undecodable). No source found for "results connecting absence of divergence to other statements".
- Content of the 2026 S-units arXiv paper not checked.

## Krasikov-Lagarias and difference-inequality methods

### Takeaway
Krasikov-Lagarias (Acta Arith. 109 (2003)) proved the count of n <= x reaching 1 exceeds x^0.84 for large x, using computer-found difference inequalities with k = 11. No later improvement found.

### Cited Findings
- Krasikov and Lagarias, "Bounds for the 3x+1 problem using difference inequalities", Acta Arith. 109(3) (2003); arXiv math/0205002 (April 2002): pi_1(x) > x^0.84 for sufficiently large x, from a system with k = 11; extends the Applegate-Lagarias x^0.81 (k = 9, 1995). Method: extracts essentially full information from difference inequalities satisfied by the counting function. [R] — [arXiv abstract](https://arxiv.org/abs/math/0205002); [Applegate-Lagarias](https://www.ams.org/mcom/1995-64-209/S0025-5718-1995-1270613-2/)
- A 2020 arXiv paper notes that getting a bound of order x would be a significant new result; it offers a heuristic lower bound. [P] — [arXiv 2003.14153](https://arxiv.org/pdf/2003.14153)
- Tao's 2019 paper cites x^0.84 as the best bound. [P] — [arXiv 1909.03562](https://arxiv.org/abs/1909.03562v5)

### Inferences
- The method yields exponents approaching 1 only slowly as k grows (0.81 to 0.84 over two steps with exponentially growing computation); it cannot give a positive-density statement and cannot touch the orbits that fail.

### Gaps
- Detailed statement of the limiting exponent attainable by the method (not retrieved; PDF unreadable).

## Rewriting systems and SAT

### Takeaway
Yolcu-Aaronson-Heule showed Collatz is equivalent to termination of a mixed binary-ternary string rewriting system and proved nontrivial weakenings automatically; the full system was not proved terminating and I found no follow-up through 2026.

### Cited Findings
- "An Automated Approach to the Collatz Conjecture", J. Automated Reasoning (2023; DOI 10.1007/s10817-022-09658-8); arXiv 2105.14697 (May 2021); CADE-28 conference version (2021). Rewriting system on mixed base representations: trailing ternary digit rewritten to binary, halving erases a trailing binary 0, 3n+1 inserts a trailing ternary 1; termination equivalent to the conjecture. A minimal termination prover with natural and arctic matrix interpretations proves nontrivial weakenings; rule-removal lemma weakens SN(R) to SN(R \ T) given SN(T/R). Also proves that the earlier unary-representation system admits no natural matrix interpretation termination proof, even with dependency pairs. [R] — [arXiv](https://arxiv.org/abs/2105.14697); [Springer JAR](https://link.springer.com/10.1007/s10817-022-09658-8)
- Quanta (Aug 2020): seven symbols, 11 rules; SAT search for matrices (one per symbol) started at 2x2; Heule estimated matrices above 12x12 overwhelm present computing; Hales: "I don't see how you'd ever completely solve it using SAT solving"; Aaronson: "It's hard to predict when a problem will be reduced to a huge but finite computation." [journalism] — [Quanta](https://www.quantamagazine.org/computer-scientists-attempt-to-corner-the-collatz-conjecture-20200826/)
- Searches for 2024-2026 follow-ups by these authors returned nothing. — [search results](https://par.nsf.gov/servlets/purl/10302524)

### Inferences
- Matrix-interpretation termination proofs bound growth in a way that the Collatz system (where orbits are conjecturally terminating but not by any known monotone measure) likely cannot satisfy; the "weakening" results are evidence of what the prover can do on strictly easier systems, not partial progress on 3x+1.

### Gaps
- Exact list of weakenings proved and the precise rules removed (paper not read in full).
- Any 2024-2026 follow-up: none found, not proof of none.

## Undecidability

### Takeaway
Conway (1972) and Kurtz-Simon (2007) show generalised Collatz-type problems are undecidable, but the 3x+1 map is one fixed instance and the proofs do not transfer.

### Cited Findings
- Conway 1972 showed generalised Collatz maps (FRACTRAN) can simulate Turing machines; "On Unsettleable Arithmetical Problems" (Amer. Math. Monthly 2013 reprint) gives Collatz-type examples. [R] — [Conway reprint](https://www.Gwern.net/doc/cs/computable/2013-conway.pdf)
- Kurtz and Simon, "The Undecidability of the Generalized Collatz Problem", TAMC 2007, LNCS 4484: a natural generalisation is undecidable (a secondary wiki says Pi^0_2-complete; not verified). [R, conference] — [researchr](https://researchr.org/publication/KurtzS07); [BBChallenge wiki](https://wiki.bbchallenge.org/wiki/Generalized_Collatz_Problem)
- MathWorld: "unfortunately, this proof cannot be applied to the original Collatz conjecture." — [MathWorld](https://mathworld.wolfram.com/CollatzConjecture.html)
- Lagarias (2010), quoted: "extraordinarily difficult problem, completely out of reach of present day mathematics"; Erdos (as cited by Lagarias 1985): "mathematics is not yet ready for such problems". [P] — [MathWorld](https://mathworld.wolfram.com/CollatzConjecture.html), [Lagarias overview](https://arxiv.org/abs/2111.02635)

### Inferences
- Undecidability of the family means no uniform method can settle all generalisations, so any proof must use arithmetic specific to the constants 2 and 3.

### Gaps
- Not found: any statement of the form "3x+1 itself is independent of a given theory".

## Formalisation

### Takeaway
No peer-reviewed or community-accepted formalisation of a substantive Collatz result exists that I could find; the notable item is Merle's conditional no-cycle Lean project (Feb 2026). A July 2026 AI-assisted Lean "disproof" of Collatz was a Lean kernel bug, not a counterexample; this is directly relevant to any Lean-based work.

### Cited Findings
- Merle (Lean Zulip, 22-25 Feb 2026): theorem `no_nontrivial_cycle_phase59`, no odd n > 1 periodic under Syracuse, under three hypotheses (Baker/Matveev, Barina 2^71, a CF hypothesis later found unfaithful); 36 Lean files, Lean 4.27.0 with Mathlib, no sorry or axioms but `native_decide` with ~16 GB RAM. Gouezel: cited results must be stated exactly as published. [U] — [Zulip](https://leanprover-community.github.io/archive/stream/113488-general/topic/Conditional.20no-cycle.20proof.20for.20Collatz.20.E2.80.94.20feedback.20welcome.html)
- July 2025 Zulip thread: purported sorry-free Lean proof judged wrong (removed Mathlib from lakefile, 32 errors, forgot to exclude zero). [U] — [Zulip](https://leanprover-community.github.io/archive/stream/113488-general/topic/Alleged.20Collatz.20Conjecture.20proof.html) (from search summary)
- Kernel bug episode: 25 July 2026 Ramana Kumar posted a GitHub project with an AI-assisted Lean "falsification"; 28 July 2026 Kiran Gopinathan reduced it to a proof of False (Lean issue #14576); fix PR within about an hour, Lean 4.32.2 released 28 July 2026; postmortem by Leonardo de Moura 1 Aug 2026. Bug: nested inductive types dropped phantom type parameters in generated auxiliary types; exploiting it needed metaprogramming that sends a crafted declaration straight to the kernel. The proof also passed an older independent checker (nanoda) with a separate projection-checking bug; Selsam (OpenAI) found other kernel implementation errors since fixed. Collatz not disproved. [journalism plus Lean team report, secondary] — [GIGAZINE, 3 Aug 2026](https://gigazine.net/gsc_news/en/20260803-collatz-lean-kernel-bug); [oss-sec post](https://seclists.org/oss-sec/2026/q3/381); [postmortem mirror](https://wpnews.pro/news/postmortem-for-kernel-soundness-bug-14576). One arXiv paper cites the fix as 4.32.1 and a later 4.34.0 fixed more; conflicting version numbers, check Lean release notes. — [arXiv 2611.09736](https://arxiv.org/pdf/2611.09736)
- Lean blueprint "Collatz-Map-Basics" (R. Stephan, rwst.github.io) and Stephan's `CRoz.lean` continued-fraction lemmas for log 3 exist, scope not read. [U] — [blueprint](https://rwst.github.io/Collatz-Map-Basics/blueprint.pdf)
- Zenodo/DEV items (Fujimoto "exit layer", March 2026) formalise narrow orbit families; the author calls the result not novel. A Jan 2026 preprint claims an Isabelle-verified proof of the full conjecture; unreviewed, not credible. [U] — [DEV](https://dev.to/fc0web/paper-158-v02-the-collatz-exit-layer-zero-sorry-lean-4-formalization-of-mp-4p-13-and-an-77m); [Zenodo](https://zenodo.org/records/18928636)
- No Coq Collatz proofs found; Coq stream-coalgebra work (Niqui 2009) is general infrastructure per the same search summary.

### Inferences
- Formalising Hercher or Simons-de Weger needs a formal Baker/Matveev-type linear-forms bound, which Mathlib lacks; Merle's strategy of taking it as a hypothesis shows this is the blocker.
- The kernel bug is a concrete reason to run independent kernels or checkers for any Lean-certified Collatz lemma (nanoda alone with old version was insufficient).

### Gaps
- No formalisation of Terras's theorem or Tao's theorem found.
- Whether Mathlib or formal-conjectures contains a Collatz statement was not checked.

## Other 2020-2026 frameworks (refereed vs unrefereed)

### Takeaway
Nothing refereed since Tao (Forum Math. Pi 2022) advances the conjecture itself beyond the items above; transfer-operator, 2-adic and spectral papers are preprints with strong self-description as "reductions".

### Cited Findings
- Tao, "Almost all Collatz orbits attain almost bounded values", Forum Math. Pi 10 (2022); arXiv 1909.03562 (Sept 2019): [R] — [Cambridge PDF](https://cambridge.org/core/services/aop-cambridge-core/content/view/1008CC2DF91AF87F66D190C5E01C907F/S2050508622000087a.pdf/almost-all-orbits-of-the-collatz-map-attain-almost-bounded-values.pdf) (excluded from scope but the benchmark).
- Hateley backward transfer operator framework (Preprints.org, v. Dec 2025); 2-adic transfer operator Zenodo preprint (v3, 15 Mar 2026) claiming spectral gap methods fail in the 2-adic setting. [U] — [Preprints.org](https://www.preprints.org/manuscript/202511.1440/v5); [Zenodo](https://zenodo.org/records/19025625)
- E. Chang, arXiv 2603.11066 and 2603.25753 (Mar 2026, with LLM assistance): self-described "not a proof of Collatz, but a sharpened reduction" to one-bit orbit mixing; claimed uniform spectral gap for the Syracuse transfer operator. [P/U] — [arXiv 2603.11066](https://arxiv.org/pdf/2603.11066); [arXiv 2603.25753](https://arxiv.org/html/2603.25753)
- arXiv 2601.04289 (Jan 2026): explicit near-conjugacy of the Collatz map and a circle rotation; framed as a perspective only. [P] — [arXiv](https://arxiv.org/html/2601.04289)
- Siegel (p,q)-adic formalism papers: arXiv 2412.02902 (2024), 2601.17030 (2026) (per a secondary site; unverified). [P] — [renaissancemachine.ai summary](https://renaissancemachine.ai/research/collatz-conjecture.html)
- Malena (2025, J. Mathematics Research 17(1)): paper titled as a proof via thermodynamic entropy decay and 2-adic analysis, in a low-profile journal; no expert acceptance found. Not a result. [U] — [IDEAS listing](https://ideas.repec.org/a/ibn/jmrjnl/v17y2025i1p1.html)
- Claimed full proofs (arXiv 2310.13035 "Collatz conjecture becomes theorem", arXiv 2309.09991, others): no expert endorsement found. [U] — [arXiv 2310.13035](https://arxiv.org/pdf/2310.13035)
- Collatz-conjecture AI-assisted claims: July 2026 Lean "disproof" invalid (see Formalisation). The secondary site's "Knight proved high cycles cannot exist" corresponds to a refereed Discrete Math paper (above).

### Inferences
- Treat spectral-gap and transfer-operator claims as unproven unless an expert (not LLM-assisted self-posting) endorses them; the reductions typically move the difficulty to an unproved mixing statement equivalent in strength to the original.

### Gaps
- Refereed status of Siegel, Hateley and Chang items not confirmed; no refereed Koopman or automata results found in 2020-2026.

## Expert assessments

### Takeaway
Consensus (Lagarias, Tao, Soundararajan): the full conjecture is out of reach of current methods; progress is realistic only for "almost all" statements, cycle bounds and computation. Tao ties it to transcendence-strength separation of powers of 2 and 3.

### Cited Findings
- Lagarias (Quanta, Dec 2019): "This is a really dangerous problem... it really is impossible"; "Now I know lots more about the problem, and I'd say it's still impossible"; Tao's result "is certainly the best result in a very long time". Soundararajan: "We really don't understand the Collatz question well at all". Tao: "You can get as close as you want to the Collatz conjecture, but it's still out of reach." — [Quanta](https://www.quantamagazine.org/mathematician-terence-tao-and-the-collatz-conjecture-20191211/)
- Tao (Sept 2019): all-N "out of reach of current techniques"; basically at least as difficult as Baker's theorem. — [Tao blog](https://terrytao.wordpress.com/2019/09/10/almost-all-collatz-orbits-attain-almost-bounded-values/)
- Tao (2011): any proof must use transcendence results or new methods; ergodic theory "is usually only able to say something meaningful about generic orbits, but not about all orbits". — [Tao 2011](https://terrytao.wordpress.com/2011/08/25/the-collatz-conjecture-littlewood-offord-theory-and-powers-of-2-and-3/)
- Lagarias's overview (AMS 2010; arXiv 2111.02635, Nov 2021 repost) covers history, what is known as of 2010 and why the problem is hard; text not decoded. — [arXiv](https://arxiv.org/abs/2111.02635)
- Hales on SAT: "I don't see how you'd ever completely solve it using SAT solving." — [Quanta 2020](https://www.quantamagazine.org/computer-scientists-attempt-to-corner-the-collatz-conjecture-20200826/)
- Gouezel (Feb 2026) on formal work: assumptions must match published statements word for word. — [Zulip](https://leanprover-community.github.io/archive/stream/113488-general/topic/Conditional.20no-cycle.20proof.20for.20Collatz.20.E2.80.94.20feedback.20welcome.html)

### Inferences
- Route ranking for a concrete next step (my judgment): (1) formal verification infrastructure (independent kernel checks, formal linear-forms inputs) is credible and bounded; (2) computing improvements affect cycle bounds only marginally; (3) cycle exclusion and divergence exclusion have no identified path; (4) rewriting/SAT and spectral reductions have no sign of reaching the full statement.

### Gaps
- No Kontorovich quote found in the sources read; no direct statement by Tao about generalisations having genuine counterexamples was located (Tao's generalisation remarks not retrieved).
- Erdos quote taken from MathWorld's citation of Lagarias 1985, not verified in the original.
