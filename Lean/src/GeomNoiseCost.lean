import GeomNoise
import GeomPlaceCost

/- The constant term of the phase correction for one noisy node,
   with the exact finite seed distribution and empirical centering. -/
noncomputable section
namespace Erdos137.Relative.Joint
open Finset Matrix Hermite
open scoped Classical Matrix BigOperators ComplexConjugate
variable {I Ω : Type} [Fintype I] [Fintype Ω] [Nonempty Ω]

namespace Endpoint.Split
variable {P : Endpoint I} (s : P.Split)

def entry (z : Vec I) (i j : I) :=
  (s.Vᵀ * s.V) i j * (z i * conj (z j)).re +
    (s.Vᵀ * s.X) i j * (z i * z j).re

theorem local_form (z : Vec I) :
    s.node.localCost (run (embed s.V) z) = ∑ i, ∑ j, s.entry z i j := by
  rw [s.local_eq]
  simp only [dot,run_act,Hermite.act,embed,mul_sum,Complex.re_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [entry,bar,mul_left_comm (z i),mul_left_comm (z i)]
  simp

theorem entry_diag (z : Vec I) (i : I) :
    s.entry z i i = (s.Vᵀ * s.V) i i * ‖z i‖^2 := by
  rw [entry,s.VX,ite_eq_left Iff.rfl,zero_mul,add_zero,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.ofReal_re]

theorem noise_pair (z : Vec I) (f : I → Ω → ℂ) (hf : ∀ i x, ‖f i x‖ = 1) (i j : I) :
    (𝔼 x, s.entry (Noise.vector z f x) i j) ≤
    s.entry z i j + if i = j then (s.Vᵀ * s.V) i i else 0 := by
  by_cases h : i = j
  · subst j
    have hv : 0 ≤ (s.Vᵀ * s.V) i i := by
      rw [Matrix.mul_apply]
      exact sum_nonneg fun _ _ => mul_self_nonneg _
    simp only [s.entry_diag,← mul_expect,ite_true]
    exact (mul_le_mul_of_nonneg_left (Noise.diag z f hf i) hv).trans_eq (by ring)
  · rcases Noise.offdiag z f h with ⟨h₁,h₂⟩
    simp only [entry,expect_add_distrib,← mul_expect,h₁,h₂,ite_eq_right h,add_zero,le_refl]

theorem noise_le (z : Vec I) (f : I → Ω → ℂ) (hf : ∀ i x, ‖f i x‖ = 1) :
    (𝔼 x, s.node.localCost (run (embed s.V) (Noise.vector z f x))) ≤
      s.node.localCost (run (embed s.V) z) + (s.Vᵀ * s.V).trace := by
  simp only [s.local_form,expect_sum_comm]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => s.noise_pair z f hf i j).trans_eq ?_
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
  rfl

theorem local_scale (h : Vec I) (r : ℝ) :
    s.node.localCost ((r:ℂ) • h) = r^2 * s.node.localCost h := by
  have q (x y : Vec I) : dot ((r:ℂ) • x) ((r:ℂ) • y) = r^2 * dot x y := by
    unfold dot
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
      show (r:ℂ) * x i * (r * y i) = ((r^2:ℝ):ℂ) * (x i * y i) by push_cast; ring]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have e : bar ((r:ℂ) • h) = (r:ℂ) • bar h := by funext i; simp [bar]
  rw [Node.localCost,energy,e,map_smul,q,q,Node.localCost,energy,mul_sub]

theorem scaled_noise {S : Type} [Fintype S] [Nonempty S] (z : S → Vec I)
    (f : I → Ω → ℂ) (hf : ∀ i x, ‖f i x‖ = 1) (r : ℝ) :
    (𝔼 x : S, 𝔼 w : I → Ω, s.node.localCost
      (((r⁻¹:ℝ):ℂ) • run (embed s.V) (Noise.vector (z x) f w))) / 2 ≤
    ((𝔼 x, s.node.localCost (run (embed s.V) (z x))) + (s.Vᵀ * s.V).trace) / (2*r^2) := by
  have he := expect_le_expect (s := univ) fun x _ => s.noise_le (z x) f hf
  rw [expect_add_distrib,Fintype.expect_const] at he
  simp_rw [s.local_scale,← mul_expect]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (sq_nonneg r⁻¹)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  simp only [div_eq_mul_inv,_root_.mul_inv_rev,inv_pow]
  ring

end Endpoint.Split

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice NumberField
namespace Batch
variable {E : Type} [Field E] [NumberField E] {X : Type} {A : Env X}
  [Finite X] [Nonempty X] (B : Batch E A) {κ : ℝ}

def noisy (hk : 0 < κ) (i : Fin B.d) (σ : E →+* ℂ)
    (f : Fin B.J.N → Ω → ℂ) (x : X) (w : Fin B.J.N → Ω) :=
  let s := B.J.split σ hk (B.spacing_pos hk)
  (((B.Y+1)⁻¹:ℝ):ℂ) • run (Endpoint.Split.embed s.V)
    (Noise.vector (B.J.centered σ (B.signal i) x) f w)

theorem noisy_le (hk : 0 < κ) (i : Fin B.d) (σ : E →+* ℂ)
    (f : Fin B.J.N → Ω → ℂ) (hf : ∀ j x, ‖f j x‖ = 1) :
    letI := Fintype.ofFinite X
    let s := B.J.split σ hk (B.spacing_pos hk)
    (𝔼 x : X, 𝔼 w : Fin B.J.N → Ω, s.node.localCost (B.noisy hk i σ f x w)) / 2 ≤
      B.nodeBill hk i σ := by
  let : Fintype X := Fintype.ofFinite X
  let s := B.J.split σ hk (B.spacing_pos hk)
  have step := Endpoint.Split.scaled_noise (I := Fin B.J.N) (Ω := Ω) s (S := X) (B.J.centered σ (B.signal i)) f hf (B.Y+1)
  dsimp only [noisy,nodeBill,energyBill]
  have hi : (fun a b : Fin B.J.N => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Fin B.J.N)) := Subsingleton.elim _ _
  rw [hi] at step
  exact step

end Batch
end Erdos137.Relative.Joint
#print axioms Erdos137.Relative.Joint.Endpoint.Split.noise_le
#print axioms Erdos137.Relative.Joint.Batch.noisy_le

namespace Erdos137.Relative.Joint.Batch
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice NumberField Finset Hermite
open scoped Classical BigOperators
variable {E : Type} [Field E] [NumberField E] {X Ω : Type} {A : Env X}
  [Finite X] [Nonempty X] [Fintype Ω] [Nonempty Ω] (B : Batch E A) {κ : ℝ}

def realized (hk : 0 < κ) (i : Fin B.d) (v : InfinitePlace E)
    (f : Fin B.J.N → Ω → ℂ) :=
  letI := Fintype.ofFinite X
  let s := B.J.split v.embedding hk (B.spacing_pos hk)
  (𝔼 x : X, 𝔼 w : Fin B.J.N → Ω,
    s.node.localCost (B.noisy hk i v.embedding f x w)) / 2 +
    B.J.price κ (fun j => s.L j j / (B.Y+1)) (fun j => (B.Y+1) * s.U j j)

theorem realized_le (hk : 0 < κ) (i : Fin B.d) (v : InfinitePlace E)
    (f : Fin B.J.N → Ω → ℂ) (hf : ∀ j x, ‖f j x‖ = 1) :
    B.realized hk i v f ≤ B.nodePrice hk i v.embedding := by
  dsimp only [realized,nodePrice]
  simp only [Pieces.L_eq,Pieces.U_eq]
  exact add_le_add (B.noisy_le hk i v.embedding f hf) le_rfl

theorem realized_cost (hk : 0 < κ) (hb : B.Admissible)
    (f : Fin B.d → InfinitePlace E → Fin B.J.N → Ω → ℂ)
    (hf : ∀ i v j x, ‖f i v j x‖ = 1) :
    B.ω * (∑ i, 𝔼 σ : E →+* ℂ,
      B.realized hk i (InfinitePlace.mk σ) (f i (InfinitePlace.mk σ))) ≤
      B.cost κ Erdos137.Up.loose := by
  let : NeZero B.d := ⟨B.pos.ne'⟩
  have hω : 0 ≤ B.ω := by rw [← B.mass 0]; exact MeasureTheory.measureReal_nonneg
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hω) (B.place_cost hk hb)
  exact sum_le_sum fun i _ => expect_le_expect fun σ _ =>
    B.realized_le hk i _ _ (hf i (InfinitePlace.mk σ))

end Erdos137.Relative.Joint.Batch
#print axioms Erdos137.Relative.Joint.Batch.realized_cost
