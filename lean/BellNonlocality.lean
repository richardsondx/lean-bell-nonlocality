import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# lean-bell-nonlocality, Tier 1 pilot

This library builds the finite local hidden variable class of
Bell nonlocality in Lean, and states the quantum side as
recorded schema forms in the same file.

The proved layer is the finite local model class: a finite
type of hidden variables, a probability distribution over it,
and response functions for two parties, Alice and Bob, each
with two settings and real response values in [-1, 1]. The
correlator of a pair of settings is the average of the product
of the responses over the hidden variable. For this class
this file proves the pointwise CHSH bound, that each
correlator lies in [-1, 1], and the CHSH bound |S| <= 2 for
the model. The file also proves a deterministic sign
obstruction over six sign values: for three parties with
response values whose squares are 1, the product of the four
triple products is 1, so no deterministic assignment gives
the GHZ sign pattern (+1, +1, +1, -1). No three party local
model is defined in this file, and the GHZ theorems are not
about the finite local model class.

The stated layer is the quantum side. The Tsirelson bound
class, |S| <= 2 * sqrt 2 for quantum correlators, and the GHZ
quantum value class, the sign pattern (+1, +1, +1, -1) with
Mermin value 4, are stated as recorded schema forms with
named parameters. Each one is labelled a recorded schema form
in its docstring. No quantum state and no observable is built
here. That layer is the GAP step.

Mathlib holds one algebraic CHSH file,
Mathlib/Algebra/Star/CHSH.lean. In that file the CHSH bound
holds for an IsCHSHTuple in a commutative ordered real
algebra: the ring is a CommRing with a StarOrderedRing
structure, an Algebra over the reals, and an IsOrderedModule
structure over the reals. The Tsirelson bound in that file
holds for general ordered star real algebras. An
IsCHSHTuple is four self-adjoint involutions, with each A
element commuting with each B element, and both Mathlib
theorems need a term of it. Both Mathlib bounds are
one-sided order inequalities. Neither is an absolute value
bound. The Mathlib file
holds no probability level local hidden variable model, no
correlators as averages, and no GHZ or Mermin file. Physlib
holds zero files in this field. The audit is in the expansion
run workspace, file evidence/audit-v3.txt.

The OpenRSI problem class this library records: Bell
nonlocality, 12 Commons problems in the Bell subfield. The
count and the field areas come from the Commons data file
data/openrsi/data/commons_founding.json in the expansion
run workspace: its Bell nonlocality subfield holds 12
problems, and they cover Bell facets, CGLMP, Werner states,
and sequential Bell tests. This file covers
the CHSH and GHZ parts at the level above. GAP.md names each
gap.

This file proves the first theorems of the finite local
class. It states recorded schema forms of the quantum
classes. It does not prove them. GAP.md names each gap.
-/

namespace BellNonlocality

/-- A probability distribution over a finite type: a function
`prob` with nonnegative values that sum to 1. -/
structure ProbDist (ι : Type*) [Fintype ι] where
  /-- The probability values. -/
  prob : ι → ℝ
  /-- Each value is nonnegative. -/
  nonneg : ∀ i, 0 ≤ prob i
  /-- The values sum to 1. -/
  sum_one : ∑ i, prob i = 1

/-- A finite local hidden variable model for two parties.
`Λ` is the finite type of hidden variables. `p` is the
distribution over `Λ`. `a` and `b` are the response functions
of Alice and Bob: `a l x` is the response of Alice at hidden
variable `l` and setting `x`, a real number in [-1, 1], and
`b` is the same for Bob. The bounds on the responses are
fields of the record. -/
structure LocalModel (Λ : Type*) [Fintype Λ] where
  /-- The distribution over the hidden variables. -/
  p : ProbDist Λ
  /-- The response function of Alice. -/
  a : Λ → Fin 2 → ℝ
  /-- The response function of Bob. -/
  b : Λ → Fin 2 → ℝ
  /-- Each response of Alice lies in [-1, 1]. -/
  ha : ∀ l x, |a l x| ≤ 1
  /-- Each response of Bob lies in [-1, 1]. -/
  hb : ∀ l x, |b l x| ≤ 1

/-- The correlator of a local model at settings `x` and `y`:
the average over the hidden variable of the product of the
two responses. -/
def correlator {Λ : Type*} [Fintype Λ] (M : LocalModel Λ)
    (x y : Fin 2) : ℝ :=
  ∑ l, M.p.prob l * (M.a l x * M.b l y)

/-- The CHSH combination of a local model:
S = E 0 0 + E 0 1 + E 1 0 - E 1 1. -/
def chsh {Λ : Type*} [Fintype Λ] (M : LocalModel Λ) : ℝ :=
  correlator M 0 0 + correlator M 0 1 + correlator M 1 0
    - correlator M 1 1

/-- A recorded schema form of the Tsirelson bound class.
`QuantumCorr` is an unconstrained parameter, a predicate on
correlator functions. Nothing in this file ties it to a
quantum model. It is meant to mark the ones a quantum model
gives, for two outcome observables on a Hilbert space, but
the parameter can be any predicate at all. The schema says each
quantum correlator function has CHSH value at most
2 * sqrt 2 in absolute value. The Hilbert space observable
layer itself is not built here. That layer is the GAP step.
This file does not prove this statement. Source: Tsirelson,
Quantum generalizations of Bell's inequality, Letters in
Mathematical Physics 4 (1980). The name is also spelled
Cirel'son. -/
def TsirelsonBoundStatement
    (QuantumCorr : (Fin 2 → Fin 2 → ℝ) → Prop) : Prop :=
  ∀ E : Fin 2 → Fin 2 → ℝ, QuantumCorr E →
    |E 0 0 + E 0 1 + E 1 0 - E 1 1| ≤ 2 * Real.sqrt 2

/-- A recorded schema form of the GHZ quantum value class.
`GHZRealizable` is an unconstrained parameter, a predicate
on triple correlator functions. Nothing in this file ties it
to a quantum model. It is meant to mark the ones the three
qubit GHZ state gives, but the parameter can be any
predicate at all. No measurement class is stated or built in
this file. The schema says
each such triple correlator function takes the sign pattern
(+1, +1, +1, -1) at the settings (0, 0, 0), (0, 1, 1),
(1, 0, 1), (1, 1, 0), and that its Mermin combination
T 0 0 0 + T 0 1 1 + T 1 0 1 - T 1 1 0 equals 4. No quantum
state is built here. That layer is the GAP step. This file
does not prove this statement. Sources: Greenberger, Horne,
and Zeilinger (1989) for the GHZ argument, Mermin, What's
wrong with these elements of reality?, Physics Today 43
(1990) for the GHZ argument in three party form, and Mermin,
Extreme quantum entanglement in a superposition of
macroscopically distinct states, Physical Review Letters 65
(1990) for the Mermin inequality form and the value 4
against the local value 2. -/
def GHZQuantumStatement
    (GHZRealizable : (Fin 2 → Fin 2 → Fin 2 → ℝ) → Prop) :
    Prop :=
  ∀ T : Fin 2 → Fin 2 → Fin 2 → ℝ, GHZRealizable T →
    T 0 0 0 = 1 ∧ T 0 1 1 = 1 ∧ T 1 0 1 = 1 ∧ T 1 1 0 = -1
      ∧ T 0 0 0 + T 0 1 1 + T 1 0 1 - T 1 1 0 = 4

/-- The key sum bound: for reals `b0` and `b1` in [-1, 1],
|b0 + b1| + |b0 - b1| <= 2. The proof squares the sum. The
square is 2 * b0^2 + 2 * b1^2 + 2 * |b0^2 - b1^2|, which is
4 * max (b0^2) (b1^2), and that is at most 4. -/
theorem abs_add_abs_sub_le_two {b0 b1 : ℝ}
    (hb0 : |b0| ≤ 1) (hb1 : |b1| ≤ 1) :
    |b0 + b1| + |b0 - b1| ≤ 2 := by
  have hb0sq : b0 ^ 2 ≤ 1 := by
    have hkey : (0 : ℝ) ≤ (1 - b0) * (1 + b0) :=
      mul_nonneg (by linarith [(abs_le.mp hb0).2])
        (by linarith [(abs_le.mp hb0).1])
    nlinarith
  have hb1sq : b1 ^ 2 ≤ 1 := by
    have hkey : (0 : ℝ) ≤ (1 - b1) * (1 + b1) :=
      mul_nonneg (by linarith [(abs_le.mp hb1).2])
        (by linarith [(abs_le.mp hb1).1])
    nlinarith
  have hprod : |b0 + b1| * |b0 - b1| = |b0 ^ 2 - b1 ^ 2| := by
    rw [← abs_mul]
    congr 1
    ring
  have hsq : (|b0 + b1| + |b0 - b1|) ^ 2 ≤ 4 := by
    have e1 : (|b0 + b1| + |b0 - b1|) ^ 2
        = (b0 + b1) ^ 2 + (b0 - b1) ^ 2
          + 2 * |b0 ^ 2 - b1 ^ 2| := by
      have hexp : (|b0 + b1| + |b0 - b1|) ^ 2
          = |b0 + b1| ^ 2 + |b0 - b1| ^ 2
            + 2 * (|b0 + b1| * |b0 - b1|) := by ring
      rw [hexp, hprod, sq_abs, sq_abs]
    rw [e1]
    rcases le_total (b1 ^ 2) (b0 ^ 2) with h | h
    · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ b0 ^ 2 - b1 ^ 2)]
      nlinarith [hb0sq, hb1sq, sq_nonneg b0, sq_nonneg b1]
    · rw [abs_of_nonpos (by linarith : b0 ^ 2 - b1 ^ 2 ≤ 0)]
      nlinarith [hb0sq, hb1sq, sq_nonneg b0, sq_nonneg b1]
  by_contra hcon
  push_neg at hcon
  have hgt : (4 : ℝ) < (|b0 + b1| + |b0 - b1|) ^ 2 := by
    have hpos : (0 : ℝ) < (|b0 + b1| + |b0 - b1|) - 2 :=
      sub_pos.mpr hcon
    have hpos2 : (0 : ℝ) < (|b0 + b1| + |b0 - b1|) + 2 := by
      have hnn : (0 : ℝ) ≤ |b0 + b1| + |b0 - b1| :=
        add_nonneg (abs_nonneg _) (abs_nonneg _)
      linarith
    have hmul := mul_pos hpos hpos2
    nlinarith
  linarith

/-- The pointwise CHSH bound: for reals `a0 a1 b0 b1` in
[-1, 1], the CHSH combination at one hidden variable obeys
|a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1| <= 2. The proof
factors the combination as a0 * (b0 + b1) + a1 * (b0 - b1)
and uses `abs_add_abs_sub_le_two`. -/
theorem chsh_pointwise {a0 a1 b0 b1 : ℝ}
    (ha0 : |a0| ≤ 1) (ha1 : |a1| ≤ 1)
    (hb0 : |b0| ≤ 1) (hb1 : |b1| ≤ 1) :
    |a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1| ≤ 2 := by
  have hfact : a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1
      = a0 * (b0 + b1) + a1 * (b0 - b1) := by ring
  have h1 : |a0 * (b0 + b1)| ≤ |b0 + b1| := by
    rw [abs_mul]
    calc |a0| * |b0 + b1| ≤ 1 * |b0 + b1| :=
          mul_le_mul_of_nonneg_right ha0 (abs_nonneg _)
      _ = |b0 + b1| := one_mul _
  have h2 : |a1 * (b0 - b1)| ≤ |b0 - b1| := by
    rw [abs_mul]
    calc |a1| * |b0 - b1| ≤ 1 * |b0 - b1| :=
          mul_le_mul_of_nonneg_right ha1 (abs_nonneg _)
      _ = |b0 - b1| := one_mul _
  calc |a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1|
      = |a0 * (b0 + b1) + a1 * (b0 - b1)| := by rw [hfact]
    _ ≤ |a0 * (b0 + b1)| + |a1 * (b0 - b1)| := abs_add_le _ _
    _ ≤ |b0 + b1| + |b0 - b1| := add_le_add h1 h2
    _ ≤ 2 := abs_add_abs_sub_le_two hb0 hb1

/-- Each correlator of a local model lies in [-1, 1]:
|E x y| <= 1. The proof bounds the sum term by term. Each
term is p l times a product of two responses, and the product
has absolute value at most 1. -/
theorem correlator_abs_le_one {Λ : Type*} [Fintype Λ]
    (M : LocalModel Λ) (x y : Fin 2) :
    |correlator M x y| ≤ 1 := by
  have hterm : ∀ l : Λ,
      |M.p.prob l * (M.a l x * M.b l y)| ≤ M.p.prob l := by
    intro l
    have hab : |M.a l x * M.b l y| ≤ 1 := by
      rw [abs_mul]
      calc |M.a l x| * |M.b l y| ≤ 1 * 1 :=
            mul_le_mul (M.ha l x) (M.hb l y)
              (abs_nonneg _) (by linarith [M.ha l x])
        _ = 1 := one_mul 1
    rw [abs_mul, abs_of_nonneg (M.p.nonneg l)]
    calc M.p.prob l * |M.a l x * M.b l y|
        ≤ M.p.prob l * 1 :=
          mul_le_mul_of_nonneg_left hab (M.p.nonneg l)
      _ = M.p.prob l := mul_one _
  calc |correlator M x y|
      = |∑ l, M.p.prob l * (M.a l x * M.b l y)| := rfl
    _ ≤ ∑ l, |M.p.prob l * (M.a l x * M.b l y)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l, M.p.prob l :=
        Finset.sum_le_sum (fun l _ => hterm l)
    _ = 1 := M.p.sum_one

/-- The CHSH bound for the finite local hidden variable
class: |S| <= 2 for each finite local model. The proof writes
S as the average of the pointwise CHSH expressions, then uses
the triangle inequality for sums and the pointwise bound.
Source of the bound in mathematics: Bell (1964) for the
original inequality, and Clauser, Horne, Shimony, and Holt
(1969) for this four correlator form. -/
theorem chsh_classical {Λ : Type*} [Fintype Λ]
    (M : LocalModel Λ) : |chsh M| ≤ 2 := by
  have hS : chsh M = ∑ l, M.p.prob l
      * (M.a l 0 * M.b l 0 + M.a l 0 * M.b l 1
        + M.a l 1 * M.b l 0 - M.a l 1 * M.b l 1) := by
    unfold chsh correlator
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hterm : ∀ l : Λ,
      |M.p.prob l * (M.a l 0 * M.b l 0 + M.a l 0 * M.b l 1
        + M.a l 1 * M.b l 0 - M.a l 1 * M.b l 1)|
        ≤ M.p.prob l * 2 := by
    intro l
    rw [abs_mul, abs_of_nonneg (M.p.nonneg l)]
    exact mul_le_mul_of_nonneg_left
      (chsh_pointwise (M.ha l 0) (M.ha l 1) (M.hb l 0)
        (M.hb l 1))
      (M.p.nonneg l)
  calc |chsh M|
      = |∑ l, M.p.prob l
          * (M.a l 0 * M.b l 0 + M.a l 0 * M.b l 1
            + M.a l 1 * M.b l 0 - M.a l 1 * M.b l 1)| := by
        rw [hS]
    _ ≤ ∑ l, |M.p.prob l
          * (M.a l 0 * M.b l 0 + M.a l 0 * M.b l 1
            + M.a l 1 * M.b l 0 - M.a l 1 * M.b l 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l, M.p.prob l * 2 :=
        Finset.sum_le_sum (fun l _ => hterm l)
    _ = 2 := by
        rw [← Finset.sum_mul, M.p.sum_one]
        norm_num

/-- The deterministic GHZ product identity: for three parties
with response values whose squares are 1, the product of the
four triple products (a0*b0*c0), (a0*b1*c1), (a1*b0*c1),
(a1*b1*c0) is 1. Each response value occurs twice in the
product, so the product is the product of the six squares. -/
theorem ghz_product_one {a0 a1 b0 b1 c0 c1 : ℝ}
    (ha0 : a0 ^ 2 = 1) (ha1 : a1 ^ 2 = 1)
    (hb0 : b0 ^ 2 = 1) (hb1 : b1 ^ 2 = 1)
    (hc0 : c0 ^ 2 = 1) (hc1 : c1 ^ 2 = 1) :
    (a0 * b0 * c0) * (a0 * b1 * c1) * (a1 * b0 * c1)
      * (a1 * b1 * c0) = 1 := by
  have hfact : (a0 * b0 * c0) * (a0 * b1 * c1)
      * (a1 * b0 * c1) * (a1 * b1 * c0)
      = (a0 ^ 2) * (a1 ^ 2) * (b0 ^ 2) * (b1 ^ 2)
        * (c0 ^ 2) * (c1 ^ 2) := by ring
  rw [hfact, ha0, ha1, hb0, hb1, hc0, hc1]
  norm_num

/-- The deterministic GHZ sign obstruction: no deterministic
assignment with response squares 1 gives the four triple
products the GHZ sign pattern (+1, +1, +1, -1), in the order
(a0*b0*c0), (a0*b1*c1), (a1*b0*c1), (a1*b1*c0). The product
of the four values would be both 1, by `ghz_product_one`,
and -1, by the pattern. -/
theorem ghz_no_local_sign_pattern {a0 a1 b0 b1 c0 c1 : ℝ}
    (ha0 : a0 ^ 2 = 1) (ha1 : a1 ^ 2 = 1)
    (hb0 : b0 ^ 2 = 1) (hb1 : b1 ^ 2 = 1)
    (hc0 : c0 ^ 2 = 1) (hc1 : c1 ^ 2 = 1)
    (h1 : a0 * b0 * c0 = 1) (h2 : a0 * b1 * c1 = 1)
    (h3 : a1 * b0 * c1 = 1) (h4 : a1 * b1 * c0 = -1) :
    False := by
  have hprod := ghz_product_one ha0 ha1 hb0 hb1 hc0 hc1
  rw [h1, h2, h3, h4] at hprod
  norm_num at hprod

end BellNonlocality

#print axioms BellNonlocality.abs_add_abs_sub_le_two
#print axioms BellNonlocality.chsh_pointwise
#print axioms BellNonlocality.correlator_abs_le_one
#print axioms BellNonlocality.chsh_classical
#print axioms BellNonlocality.ghz_product_one
#print axioms BellNonlocality.ghz_no_local_sign_pattern
