import ShiftGalois

namespace Erdos137.Shift.Band
open Erdos137.Relative Erdos137.Scalar Erdos137.Scalar.Sink Finset Filter NumberField Module
open Erdos137.Scalar.Sink.Cyclotomic
open scoped Classical
noncomputable section
variable {X M : ℕ} {E F : Type} [Field E] [NumberField E] [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) [Field F] [NumberField F] [Algebra F E]
  [IsGalois ℚ E] [IsGalois F E] (hF : finrank ℚ F = 2)
  (K : Type) [Field K] [NumberField K] [Algebra K E]
  (hm : M.Prime) (hx : 1 ≤ (X:ℝ)) (hf : (X:ℝ) < M-1)
  (Y : ℝ) (A : Gal(E/F) × Bool → Matrix (Fin 2) (Fin 2) E) (hd : ∀ j, (A j).det ≠ 0)

def tariffs (D : ∀ i, Fiber hζ hF i × Cell X → Fiber hζ hF i × Cell X → ℝ)
    (i : Clusters hζ) : Account ((family hζ hm hf hF Y A hd).J i) X :=
  table (J := (family hζ hm hf hF Y A hd).J i) hζ hm hx i.val
    (fun j => baseEquiv hF ((family hζ hm hf hF Y A hd).slice i |>.label j)) (D i)

abbrev systems (i : Clusters hζ) := orbit hm hf i.val

set_option maxHeartbeats 1400000 in
include hx in
theorem cluster_budget (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤)
    (r : ℕ) (B ε : ℝ) (hB : 0 ≤ B) (he : 0 < ε)
    (hM : 2*(X:ℝ) ≤ M-1) (htail : tailScale r (finrank ℚ K) X B M ≤ ε/3)
    (D : ∀ i, Fiber hζ hF i × Cell X → Fiber hζ hF i × Cell X → ℝ) :
    let C := family hζ hm hf hF Y A hd
    let R := systems hζ hm hf
    let P := tariffs hζ hF hm hx hf Y A hd D
    ∃ k : ℕ, 0 < k ∧ ∀ n Z : ℕ, k ≤ n → (Z:ℝ) ≤ B*n →
      ∃ w : ℕ, 0 < w ∧ 2*Z ≤ k*w ∧
      ∀ (Q : ∀ i, Lines (C.J i) (R i) Y Z) (m : ℕ),
      ∃ᶠ t in atTop, (X:ℝ) < t ∧
        finrank ℚ E * lineTotal C R P Q r n m w k t + edgeTotal C R Q r n w k t ≤
          finrank ℚ E * (ε*index n) := by
  intro C R P
  obtain ⟨ht,hj⟩ := cluster_sizes hζ hF K hm hf Y A hd hg
  obtain ⟨k,hk,h⟩ := small_schedule C R P r (finrank ℚ K) (finrank ℚ E) B ε hB he
    (by exact_mod_cast hx) hM ht (fun i => (hj i).2) htail (fun i => size (S:=C.J i × Cell X) (D i))
    (fun i => size_nonneg (S:=C.J i × Cell X) (D i)) (fun i => table_bound (J:=C.J i) hζ hm hx i.val (fun j => baseEquiv hF ((C.slice i).label j)) (D i))
  refine ⟨k,hk,fun n Z hn hz => ?_⟩
  obtain ⟨w,hw,hw',hh⟩ := h n Z hn hz
  refine ⟨w,hw,hw',fun Q m => ?_⟩
  exact ((hh Y Q m).and_eventually (eventually_gt_atTop (X:ℝ))).mono (fun _ h => h.symm)

end
end Erdos137.Shift.Band
#print axioms Erdos137.Shift.Band.cluster_budget
