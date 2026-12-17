import UpJetGridStage

namespace Erdos137.Price.Past
open Finset Real Filter OAI.NumberTheory.Beal Erdos137.Up
open Erdos137.Scalar.Frame.Cold.Prior
open scoped Classical
noncomputable section
variable {t : ℝ} {N G X Y : ℕ} (m : Mesh t)
  (i : Fin N) (x : {j : Fin N // i < j} → ℝ)
  (w : Fin N → ℝ) (hw : ∀ j, 0 < w j)

/-- The old list contains every earlier mesh piece and every filler,
including unused symbols. Its index and lengths do not depend on history. -/
abbrev Index (m : Mesh t) (i : Fin N) (X Y : ℕ) :=
  {j : Fin N // i < j} × (↥m.s ⊕ Unit) × Parts X Y

def shape (j : Fin N) : (↥m.s ⊕ Unit) → Band :=
  Sum.elim m.band (fun _ => ⟨1, exp (w j),zero_lt_one,one_lt_exp_iff.mpr (hw j)⟩)

def old (u : Index m i X Y) : Band :=
  (shape m w hw u.1.val u.2.1).scale (portion u.2.2 * exp (x u.1))
    (mul_pos (portion_pos _) (exp_pos _))

theorem old_len (u : Index m i X Y) :
    (old m i x w hw u).len = (shape m w hw u.1.val u.2.1).len := Band.len_scale ..

theorem width_le (ht : log t ≤ (G:ℝ)/2) (hu : ∀ j, w j ≤ (G:ℝ)/2)
    (u : Index m i X Y) : (old m i x w hw u).len ≤ (G:ℝ)/2 := by
  rw [old_len]
  rcases u with ⟨j,z,l⟩
  rcases z with z|z
  · change (m.band z).len ≤ _
    rw [Band.len_eq]
    apply le_trans _ ht
    exact (sub_le_self _ (log_nonneg (m.ge _ z.property))).trans
      (log_le_log (m.band z).hi_pos (m.top _ z.property))
  change log (exp (w j.val) / 1) ≤ _
  rw [div_one,log_exp]
  exact hu _

theorem count (hN : N ≤ G^4)
    (hm : Fintype.card ((↥m.s ⊕ Unit) × Parts X Y) ≤ G) :
    Fintype.card (Index m i X Y) ≤ G^5 := by
  have hh : Fintype.card {j : Fin N // i < j} ≤ N :=
    (Fintype.card_le_of_injective _ (Subtype.val_injective
      (p:=fun j : Fin N => i < j))).trans_eq (Fintype.card_fin _)
  unfold Index
  rw [Fintype.card_prod,pow_succ]
  exact Nat.mul_le_mul (hh.trans hN) hm

theorem capacity (hG : 4 ≤ G) (hN : N ≤ G^4)
    (hm : Fintype.card ((↥m.s ⊕ Unit) × Parts X Y) ≤ G)
    (ht : log t ≤ (G:ℝ)/2) (hu : ∀ j, w j ≤ (G:ℝ)/2) :
    (∑ u : Index m i X Y, (old m i x w hw u).len) +
      Fintype.card (Index m i X Y) * (log t + 3) ≤ (G:ℝ)^80 := by
  have hh : (Fintype.card (Index m i X Y):ℝ) ≤ (G:ℝ)^5 :=
    by exact_mod_cast count m i hN hm
  have hg : 4 ≤ (G:ℝ) := by exact_mod_cast hG
  have hv : (∑ u : Index m i X Y, (old m i x w hw u).len) ≤
      Fintype.card (Index m i X Y) * ((G:ℝ)/2) := by
    simpa only [sum_const,card_univ,nsmul_eq_mul] using
      (sum_le_sum (s:=univ) (fun u _ => width_le m i x w hw ht hu (X:=X) (Y:=Y) u))
  refine le_trans (add_le_add hv (le_refl _)) ?_
  rw [← mul_add]
  have hsum : (G:ℝ)/2 + (log t + 3) ≤ (G:ℝ)^2 := by nlinarith only [ht,hg]
  refine (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by linarith only [hg]) (by decide)

theorem relative_old (θ : ℝ) (u : Index m i X Y) :
    relativeTile θ u.2.2 (old m i x w hw u) =
      (shape m w hw u.1.val u.2.1).scale (exp (θ+x u.1)) (exp_pos _) := by
  have hp := portion_pos u.2.2
  ext <;> simp only [relativeTile,old,Band.lo_scale,Band.hi_scale,exp_add] <;> field_simp

theorem high (G X Y : ℕ) (y : ℝ) :
    ∀ᶠ θ : ℝ in atTop, ∀ u : Index m i X Y,
      y ≤ (padded G (relativeTile θ u.2.2 (old m i x w hw u))).lo :=
  eventually_all.mpr fun u => (tile_high u.2.2 (old m i x w hw u) G).eventually (eventually_ge_atTop y)

end
end Erdos137.Price.Past
#print axioms Erdos137.Price.Past.capacity
#print axioms Erdos137.Price.Past.relative_old
#print axioms Erdos137.Price.Past.high
