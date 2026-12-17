import GeomClock

/- Scaling the reciprocal weights and both triangular matrices
   on a copy of the group. The terms in log scale cancel. -/
noncomputable section
namespace Erdos137.Relative.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice Finset NumberField Real Hermite
open scoped Classical BigOperators
variable {E : Type} [Field E] [NumberField E] {X : Type} {A : Env X}

namespace Pieces
variable (J : Pieces E) {κ a : ℝ}

private theorem scale_term {p q l u : ℝ} (ha : 0 < a) (hp : 0 < p) (hq : 0 < q)
    (hl : 0 < l) (hu : 0 < u) :
    (a*p*(log (a*p)-eulerMascheroniConstant)-a*q*(log (a*q)-eulerMascheroniConstant))/2 -
      (a*p*log (√a*l) + a*q*log (u/√a)) =
    a * ((p*(log p-eulerMascheroniConstant)-q*(log q-eulerMascheroniConstant))/2 -
      (p*log l+q*log u)) := by
  have hr := Real.sqrt_pos.mpr ha
  rw [log_mul ha.ne' hp.ne',log_mul ha.ne' hq.ne',log_mul hr.ne' hl.ne',
    log_div hu.ne' hr.ne',log_sqrt ha.le]
  ring

theorem scale_price (hk : 0 < κ) (ha : 0 < a) (L U : Fin J.N → ℝ)
    (hl : ∀ i, 0 < L i) (hu : ∀ i, 0 < U i) :
    J.price (a*κ) (fun i => √a * L i) (fun i => U i / √a) =
      a * J.price κ L U := by
  have h₁ (i) : J.p (a*κ) i = a * J.p κ i := mul_div_assoc ..
  have h₂ (i) : J.q (a*κ) i = a * J.q κ i := mul_div_assoc ..
  unfold price
  simp_rw [h₁,h₂,Finset.sum_div,← sum_sub_distrib]
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  exact scale_term ha (div_pos hk (J.band i).pos) (div_pos hk (J.band i).hi_pos) (hl i) (hu i)

end Pieces

namespace Batch
variable [Finite X] (B : Batch E A) {κ : ℝ}

omit [Finite X] in
theorem lower_pos (hk : 0 < κ) (σ : E →+* ℂ) (i : Fin B.J.N) :
    0 < B.lower hk σ i :=
  div_pos (B.J.diagonals σ hk (B.spacing_pos hk) i).1 (by linarith [B.nonneg])

omit [Finite X] in
theorem upper_pos (hk : 0 < κ) (σ : E →+* ℂ) (i : Fin B.J.N) :
    0 < B.upper hk σ i :=
  mul_pos (by linarith [B.nonneg]) (B.J.diagonals σ hk (B.spacing_pos hk) i).2

def gain (κ : ℝ) (g : Factor) := B.ω * g.val / κ

omit [Finite X] in
theorem gain_pos (hk : 0 < κ) (hω : 0 < B.ω) (g : Factor) :
    0 < B.gain κ g := div_pos (mul_pos hω g.property) hk

def copyPrice (hk : 0 < κ) (g : Factor) (i : Fin B.d) (σ : E →+* ℂ) :=
  let a := B.gain κ g
  a * B.nodeBill hk i σ +
  B.J.price (a*κ) (fun j => √a * B.lower hk σ j) (fun j => B.upper hk σ j / √a)

theorem copy_eq (hk : 0 < κ) (g : Factor) (hω : 0 < B.ω) (i : Fin B.d) (σ : E →+* ℂ) :
    κ * B.copyPrice hk g i σ = g.val * (B.ω * B.nodePrice hk i σ) := by
  dsimp only [copyPrice]
  rw [B.J.scale_price hk (B.gain_pos hk hω g) _ _ (B.lower_pos hk σ) (B.upper_pos hk σ),
    ← mul_add,← mul_assoc,gain,mul_div_cancel₀ _ hk.ne',nodePrice]
  ring

theorem copy_noise {Ω : Type} [Fintype Ω] [Nonempty Ω] [Nonempty X]
    (hk : 0 < κ) (g : Factor) (hω : 0 < B.ω) (i : Fin B.d) (σ : E →+* ℂ)
    (f : Fin B.J.N → Ω → ℂ) (hf : ∀ j x, ‖f j x‖ = 1) :
    letI := Fintype.ofFinite X
    let s := B.J.split σ hk (B.spacing_pos hk)
    (𝔼 x : X, 𝔼 w : Fin B.J.N → Ω,
      s.node.localCost ((↑(√(B.gain κ g)):ℂ) • B.noisy hk i σ f x w)) / 2 ≤
      B.gain κ g * B.nodeBill hk i σ := by
  have ha := B.gain_pos hk hω g
  dsimp only
  simp_rw [Endpoint.Split.local_scale,sq_sqrt ha.le,← mul_expect]
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (B.noisy_le hk i σ f hf) ha.le

end Batch
end Erdos137.Relative.Joint
#print axioms Erdos137.Relative.Joint.Batch.copy_eq
#print axioms Erdos137.Relative.Joint.Batch.copy_noise

namespace Erdos137.Relative.Joint.Plan
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice Finset NumberField Real
open scoped Classical BigOperators
variable {E : Type} [Field E] [NumberField E] {X : Type} {A : Env X}
  [Finite X] (G : Plan E A) {κ : ℝ}

def sheet (hk : 0 < κ) (g : Factor) (v : InfinitePlace E) :=
  ∑ j, ∑ i, (G.group j).copyPrice hk g i v.embedding

theorem sheet_eq (hk : 0 < κ) (g : Factor) (v : InfinitePlace E) :
    κ * G.sheet hk g v = g.val * G.atPlace hk v := by
  unfold sheet atPlace
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum,mul_sum,mul_sum]
  have hω : 0 ≤ (G.group j).ω := by
    let : NeZero (G.group j).d := ⟨(G.group j).pos.ne'⟩
    rw [← (G.group j).mass 0]
    exact MeasureTheory.measureReal_nonneg
  rcases hω.eq_or_lt with h|h
  · simp [Batch.copyPrice,Batch.gain,← h,Pieces.price,Pieces.p,Pieces.q]
  exact sum_congr rfl fun i _ => (G.group j).copy_eq hk g h i v.embedding

theorem sheet_sum (hk : 0 < κ) {I : Type} [Fintype I] (f : I → Factor) :
    (∑ j, (f j).val * (κ * G.rest.fee)) +
    (𝔼 σ : E →+* ℂ, ∑ j, κ * G.sheet hk (f j) (InfinitePlace.mk σ)) =
      (∑ j, (f j).val) * G.nominal hk := by
  simp_rw [G.sheet_eq hk,expect_sum_comm,← mul_expect]
  rw [← sum_mul,← sum_mul,← mul_add,nominal]

end Erdos137.Relative.Joint.Plan
#print axioms Erdos137.Relative.Joint.Plan.sheet_sum
