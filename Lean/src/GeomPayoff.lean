import GeomPerturb

/-! Passing from pointwise comparisons on the corrected tensor to
the target finite sum. The auxiliary set is fixed before ε. -/
namespace Erdos137.Relative.Newton
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Gauss Cone Finset NumberField Real Filter
open scoped Classical BigOperators
noncomputable section

variable {A K X : Type} [Field A] [Field K] [NumberField K]
  [Fintype X] {i : K →+* A} {S : Gauss.System i}

def mass (W : Finset (FinPlace K)) := ∑ v ∈ W, v.place.weight

def localGap (S : Gauss.System i) (t C : ℝ)
    (H : ∀ v : FinPlace K, S.Ω v t → ℝ) (v : FinPlace K) :=
  S.mean v t (fun s => C - H v s)

theorem payoff (hS : Core S) (L : Layout Plane X) {B : X → A}
    {W V : Finset (FinPlace K)} (hd : Disjoint W V)
    {n t : ℝ} (hn : 0 < n) (ht : 0 < t) (C a ε D : ℝ)
    (H : ∀ v : FinPlace K, S.Ω v t → ℝ)
    (hb : ∀ v, Mean.Bdd (H v))
    (G : (K →+* ℂ) → ℝ)
    (hc : a+n*(C-2*ε) ≤ cost S S.cold L B)
    (hw : ∀ v ∈ W, ∀ ω : S.Ω v t,
      cost S (S.lab ω) L B ≤ a+n*(H v ω+2*ε))
    (hv : ∀ v ∈ V, ∀ ω : S.Ω v t,
      cost S (S.lab ω) L B ≤ a+n*(C+2*ε))
    (hpf : (∑ v ∈ W ∪ V, v.place.weight * loss S L B v t) ≤
      t * 𝔼 σ, (n/t*(G σ + D)+2*n*ε)) :
    (∑ v ∈ W, v.place.weight * localGap S t C H v) ≤
      (𝔼 σ, G σ) + D + (2*t + 4*(mass W + mass V))*ε := by
  have h₁ (v : FinPlace K) (h : v ∈ W) :
      n * localGap S t C H v - 4*n*ε ≤ loss S L B v t := by
    unfold loss localGap
    rw [← Mean.mul,← Mean.const (S.mean v t) (4*n*ε),← Mean.sub]
    apply Mean.mono _
      ((((Mean.Bdd.const C).sub (hb v)).smul n).sub (.const _))
      ((Mean.Bdd.const _).sub (hS.bdd_real L _ v t))
    intro ω
    change n*(C-H v ω) - 4*n*ε ≤ cost S S.cold L B - cost S (S.lab ω) L B
    linarith only [hc,hw v h ω]
  have h₂ (v : FinPlace K) (h : v ∈ V) : -(4*n*ε) ≤ loss S L B v t := by
    apply Mean.const_le _ ((Mean.Bdd.const _).sub (hS.bdd_real L _ v t))
    intro ω
    change _ ≤ cost S S.cold L B - cost S (S.lab ω) L B
    linarith only [hc,hv v h ω]
  rw [sum_union hd] at hpf
  have h₃ := (add_le_add
    (sum_le_sum (s:=W) fun v h => mul_le_mul_of_nonneg_left (h₁ v h) v.place.weight_pos.le)
    (sum_le_sum (s:=V) fun v h => mul_le_mul_of_nonneg_left (h₂ v h) v.place.weight_pos.le)).trans hpf
  simp_rw [mul_sub,mul_left_comm _ n (localGap _ _ _ _ _),sum_sub_distrib,
    ← sum_mul,← mul_sum,expect_add_distrib,← mul_expect,expect_add_distrib,
    expect_const univ_nonempty] at h₃
  rw [mul_add,← mul_assoc t (n/t),mul_div_cancel₀ _ ht.ne'] at h₃
  apply le_of_mul_le_mul_left _ hn
  unfold mass
  linarith only [h₃]

end
end Erdos137.Relative.Newton
#print axioms Erdos137.Relative.Newton.payoff
