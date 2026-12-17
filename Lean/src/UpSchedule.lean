import UpChoose
import ShiftClusters
import ScalarBuiltBoard

namespace Erdos137.Up
open NumberField Module Filter Erdos137.Scalar Erdos137.Scalar.Sink Erdos137.Relative
open Erdos137.Scalar.Sink.Cyclotomic Erdos137.Shift.Band
open scoped Classical
noncomputable section

variable {X : ℕ} {ε : ℝ} {K : Type} [Field K] [NumberField K]
    (a : Choice K X ε) [NeZero a.M]
    {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]
    [Algebra K E] [Algebra F E] [IsGalois ℚ E] [IsGalois F E]
    [IsTotallyComplex E] [IsTotallyReal F] {ζ : E} (hζ : IsPrimitiveRoot ζ a.M)
    (hF : finrank ℚ F = 2) (hX : 9 ≤ X)
    (A : Gal(E/F) × Bool → Matrix (Fin 2) (Fin 2) E) (hd : ∀ j, (A j).det ≠ 0)

lemma xge {X : ℕ} (h : 9 ≤ X) : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)

set_option maxHeartbeats 1800000 in
theorem charge_schedule (he : 0 < ε)
    (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤)
    (D : ∀ i, Fiber hζ hF i × Cell X → Fiber hζ hF i × Cell X → ℝ) :
    let C := family hζ a.prime a.far hF X A hd
    let R := systems hζ a.prime a.far
    let P := tariffs hζ hF a.prime (xge hX) a.far X A hd D
    let d := (finrank F E:ℝ)
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ q : ℕ in atTop,
      let n := 2*(a.r*q)
      0 < n ∧ Even n ∧ ∃ z Z w : ℕ, 0 < z ∧ Z+1 = 2^z ∧ 32*(a.r*q) ≤ Z ∧
      (Z:ℝ) ≤ 32*n ∧ 0 < w ∧ 2*Z ≤ k*w ∧
      ∃ p, C.Receipts a.r q Z p ∧
      ∃ Q : Boards hζ a.prime a.far hF X Z,
      BuiltDisplay hζ a.prime a.far hF X A hd a.r q True p Q ∧ ∀ m : ℕ,
      ∃ᶠ t in atTop, (X:ℝ) < t ∧
        average C p + finrank ℚ E * lineTotal C R P Q a.r n m w k t +
          edgeTotal C R Q a.r n w k t ≤
        2*d*(n+1)*n^2*(Trace.profile X).A + index n/2*edgeVolume F E +
          2*ε*(2*d)*index n := by
  intro C R P d
  obtain ⟨k,hk,hk'⟩ := cluster_budget hζ hF K a.prime (xge hX) a.far X A hd hg
    a.r 32 ε (by norm_num) he a.gap a.tail D
  refine ⟨k,hk,?_⟩
  filter_upwards [eventually_ge_atTop k] with q hq
  intro n
  have hp := a.pos
  have hq' := hk.trans_le hq
  have hn : 0 < n := by unfold n; positivity
  have hkn : k ≤ n := hq.trans ((Nat.le_mul_of_pos_left _ hp).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)))
  obtain ⟨z,Z,hz,hz',hZ,hb⟩ := cap_at hp hq'
  obtain ⟨w,hw,hw',hs⟩ := hk' n Z hkn hb
  obtain ⟨p,hp',Q,hQ,hc⟩ := exchange_built hζ a.prime a.far hF X A hd hX a.odd a.r q Z hp hZ
  refine ⟨hn,even_two_mul _,z,Z,w,hz,hz',hZ,hb,hw,hw',p,hp',Q,hQ,fun m => ?_⟩
  apply (hs Q m).mono
  rintro t ⟨ht,h⟩
  refine ⟨ht,?_⟩
  have hh : (finrank ℚ E:ℝ) = 2*d := by
    rw [← finrank_mul_finrank ℚ F E,hF,Nat.cast_mul,Nat.cast_ofNat]
  have hm := mul_le_mul_of_nonneg_right a.mesh
    (show 0 ≤ (2*d)*index n by unfold d index; positivity)
  rw [hh] at h ⊢
  change average C p ≤ 2*d*(n+1)*n^2*(Trace.profile X).A + index n/2*edgeVolume F E +
    Core.mesh a.r*(2*d)*index n at hc
  linarith only [hc,h,hm]

end
end Erdos137.Up
#print axioms Erdos137.Up.charge_schedule
