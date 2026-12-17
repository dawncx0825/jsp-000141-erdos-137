import ShiftBilinArch
import ShiftBilinCongr

namespace Erdos137.Shift.Pair
open Real Finset Filter Topology
noncomputable section
variable {M : ℕ} {a X A B P Q : ℝ}

theorem bilin_family (hM : M.Prime) (c : (ZMod M)ˣ) (hb : 0 < B) (hA : B < A)
    (ha : 0 < a) (hx : a ≤ X) (hs : M*A*a ≤ 1) (J : Rows) :
    bilin M a X (family hM c hb hA) J = moved hM c a A B J X := by
  have hp : polarized a X M (vals J) (vals (family hM c hb hA)) =
      polarized a X M (vals J) (move c (profile M A B)) :=
    polarized_congr ha hx (fun _ _ _ _ => rfl) (fun _ hi _ hu => family_eval hM c hb hA hi hu.le)
  have hr : momentsForm M a X (family hM c hb hA) J = rankMoment M A B X * logSum a X M (vals J) +
      logMoment M A B X * rankSum a X M (vals J) := family_correction hM c hb hA ha hx hs _
  rw [bilin,arch_family hM c hb hA ha hx hs,hp,hr,moved,← add_assoc]
  rfl

theorem balanced_bilin (hM : M.Prime) (c : (ZMod M)ˣ) (hb : 0 < B) (hA : B < A)
    (ha : 0 < a) (hs : M*A*a ≤ 1) (J : Rows)
    (hw : ∀ j ∈ tags M, ∃ K, ∀ u, 0 < u → |(J j).eval u| ≤ K)
    (hz : ∀ j ∈ tags M, ∀ u, 0 < u → u < a → (J j).eval u = 0) :
    Balanced (fun X => bilin M a X (family hM c hb hA) J) := by
  obtain ⟨w,hw',ht⟩ := balanced_moved hM c ha hs hb hA J hw hz
  refine ⟨w,hw',ht.congr' ?_⟩
  filter_upwards [eventually_ge_atTop a] with X hx
  rw [bilin_family hM c hb hA ha hx hs]

theorem balanced_cross (hM : M.Prime) (c d : (ZMod M)ˣ) (hb : 0 < B) (hA : B < A)
    (hq : 0 < Q) (hP : Q < P) (ha : 0 < a) (hs : M*A*a ≤ 1) (ht : M*P*a ≤ 1) :
    Balanced (fun X => bilin M a X (family hM c hb hA) (family hM d hq hP)) :=
  balanced_bilin hM c hb hA ha hs _ (family_bound hM d hq hP) (family_zero hM d hq hP ht)

theorem balanced_W_family (hM : M.Prime) (c : (ZMod M)ˣ) (hb : 0 < B) (hA : B < A)
    (ha : 0 < a) (hs : M*A*a ≤ 1) :
    Balanced (fun X => W M a X (family hM c hb hA)) := by
  simpa only [W,div_eq_mul_inv,mul_comm] using
    (balanced_cross hM c c hb hA hb hA ha hs hs).mul ((2*((tags M).card:ℝ))⁻¹)

end
end Erdos137.Shift.Pair
#print axioms Erdos137.Shift.Pair.bilin_family
#print axioms Erdos137.Shift.Pair.balanced_bilin
#print axioms Erdos137.Shift.Pair.balanced_cross
