import ScalarCyclotomic
import ShiftBilin
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

namespace Erdos137.Price
open Real Finset NumberField Erdos137.Shift Pair Erdos137.Scalar.Sink.Cyclotomic
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] {M : ℕ} [NeZero M]
  {ζ : E} (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)

def tag (g : Gal(E/ℚ)) : ↥(tags M) :=
  ⟨expo hζ g, by rw [tags_prime hm]; exact mem_Ico.mpr (bounds hζ hm.one_lt g)⟩

def fiber (j : ℕ) := univ.filter (fun g : Gal(E/ℚ) => expo hζ g = j)

def size := ((fiber hζ 1).card:ℝ)

def project (T : Gal(E/ℚ) → JumpTest) : Rows :=
  fun j => JumpTest.scale (size hζ)⁻¹ (JumpTest.sum (fiber hζ j) T)

def lift (F : Rows) (g : Gal(E/ℚ)) := F (expo hζ g)

include hm in
theorem expo_surj [IsGalois ℚ E] {j : ℕ} (hj : j ∈ tags M) :
    ∃ g : Gal(E/ℚ), expo hζ g = j := by
  rw [tags_prime hm] at hj
  obtain ⟨hj,hu⟩ := mem_Ico.mp hj
  have hc := (hm.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hj hu)).symm
  have hi := Polynomial.cyclotomic.irreducible_rat hm.pos
  have he : IsConjRoot ℚ (ζ^j) ζ := by
    rw [isConjRoot_def,← (hζ.pow_of_coprime _ hc).minpoly_eq_cyclotomic_of_irreducible hi,
      ← hζ.minpoly_eq_cyclotomic_of_irreducible hi]
  obtain ⟨g,hg⟩ := he.exists_algEquiv
  exact ⟨g,hζ.pow_inj (bounds hζ hm.one_lt g).2 hu ((hζ.autToPow_spec ℚ g).trans hg)⟩

theorem expo_eq (g k : Gal(E/ℚ)) :
    expo hζ g = expo hζ k ↔ hζ.autToPow ℚ g = hζ.autToPow ℚ k :=
  ⟨fun h => Units.ext (ZMod.val_injective M h),fun h => by rw [expo,expo,h]⟩

include hm in
theorem expo_one : expo hζ 1 = 1 := by
  have h := (bounds hζ hm.one_lt 1).1
  unfold expo at *
  rw [map_one,Units.val_one] at *
  simpa using (ZMod.val_natCast_of_lt hm.one_lt)

include hm in
theorem fiber_pos : 0 < size hζ := by
  unfold size
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨1,mem_filter.mpr ⟨mem_univ _,expo_one hζ hm⟩⟩)

include hm in
theorem fiber_card [IsGalois ℚ E] {j : ℕ} (hj : j ∈ tags M) :
    ((fiber hζ j).card:ℝ) = size hζ := by
  obtain ⟨g,rfl⟩ := expo_surj hζ hm hj
  unfold size
  congr 1
  symm
  refine card_bij (fun k _ => g*k) ?_ ?_ ?_
  · intro k hk
    have h := (expo_eq hζ k 1).mp ((mem_filter.mp hk).2.trans (expo_one hζ hm).symm)
    exact mem_filter.mpr ⟨mem_univ _,(expo_eq hζ _ _).mpr (by rw [map_mul,h,map_one,mul_one])⟩
  · exact fun _ _ _ _ h => mul_left_cancel h
  · intro k hk
    have h := (expo_eq hζ k g).mp (mem_filter.mp hk).2
    refine ⟨g⁻¹*k,mem_filter.mpr ⟨mem_univ _,?_⟩,mul_inv_cancel_left _ _⟩
    rw [← expo_one hζ hm,expo_eq,map_one,map_mul,map_inv,h,inv_mul_cancel]

end
end Erdos137.Price
#print axioms Erdos137.Price.fiber_card
