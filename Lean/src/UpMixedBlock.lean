import UpMix

namespace Erdos137.Up
open Erdos137.Shift Finset MeasureTheory Erdos137.Relative Erdos137.Shift.Band
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] (V W P Q : I → JumpTest) {X : ℕ} {t : ℝ}

theorem mixed_block (b : Bool) (hx : 1 ≤ X) (ht : (X:ℝ) ≤ t)
    (g : ℝ → ℝ → ℝ)
    (hg : ∀ u v : ℝ, 1 ≤ u → u < X → (X:ℝ) < v →
      g u v = if v < t then -netProd V W P Q u v else 0) :
    netBlock 1 X X t (archK b) V W P Q =
      ∑ c : Cell X, ∫ u in left c..right c, Scalar.Sink.inner b (g u) X u := by
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have he := net_eval V W P Q b hx' (zero_lt_one.trans_le hx') ht
  rw [← he.val,split_cell hx he.int]
  refine sum_congr rfl fun s _ => intervalIntegral.integral_congr_uIoo ?_
  obtain ⟨hl,hb,hr⟩ := Band.bounds s
  rw [Set.uIoo_of_le hb]
  intro u hu
  have hu1 := hl.trans hu.1.le
  have hu2 := hu.2.trans_le hr
  exact physical_response V W P Q b le_rfl ht (zero_lt_one.trans_le hu1) hu2 _
    (fun v => hg u v hu1 hu2) (fun _ hv hv' => (hv.not_ge hv'.le).elim)

theorem flip_net (b : Bool) (a r c d : ℝ) :
    netBlock a r c d (archK b) V W P Q =
      netBlock c d a r (archK b) W V Q P := by
  have he (J T : JumpTest) :
      block a r c d (archK b) J T = block c d a r (archK b) T J := by
    rw [block_flip,show (fun x y => archK b y x) = archK b from
      funext fun x => funext fun y => K_comm b y x]
  simp only [netBlock,he]

theorem kernel_total (b : Bool) {x : ℝ} (hx : 1 ≤ x) (ht : x ≤ t)
    (hz : ∀ u v, x ≤ u → u < t → x ≤ v → v < t → netProd V W P Q u v = 0) :
    (∑ i, Pair.kernel 1 t (archK b) (V i) (W i)) -
      (∑ i, Pair.kernel 1 t (archK b) (P i) (Q i)) =
    netBlock 1 x 1 x (archK b) V W P Q + netBlock 1 x x t (archK b) V W P Q +
      netBlock 1 x x t (archK b) W V Q P := by
  rw [flip_net W V Q P b]
  have h0 := net_zero ht ht V W P Q hz (archK b)
  simp only [split_kernel hx ht,sum_add_distrib,netBlock] at h0 ⊢
  linarith only [h0]

end
end Erdos137.Up
#print axioms Erdos137.Up.mixed_block
#print axioms Erdos137.Up.kernel_total
