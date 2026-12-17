import UpLeafShare
import UpRoster

namespace Erdos137.Up
open Erdos137.Relative Erdos137.Shift Erdos137.Shift.Band Erdos137.Price Finset NumberField
open Erdos137.Scalar.Sink
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  {X M Z : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (h : (ZMod M)ˣ) {J : Type} [Fintype J] (act : J → Gal(E/ℚ))
  {t : ℝ} (ht : 1 ≤ t) (p : Label J X) (hp : Valid Z p)

abbrev Parts (X Z : ℕ) := Leaves (Bool × Cell X) Z

def blank (E : Type) [Field E] [NumberField E] := blend (fun _ : Empty => (fun _ : Gal(E/ℚ) => emptyTest))
  (fun _ => 0)

theorem blank_eval (σ : Gal(E/ℚ)) (u : ℝ) :
    (blank E σ).eval u = 0 := by simp [blank,blend,JumpTest.sum_eval]

include ht in
theorem blank_fee : fee hζ t (blank E) = 0 := by
  rw [← dot_fee]
  simp [blank,dot_blend hζ ht]

def allocate : Parts X Z → Actual E
  | .inl _ => blend (galSingle act) p.2
  | .inr i => putLeaf p.1 hp.1 (blank E) (actualUnit hζ hm h) i

theorem allocate_value (σ : Gal(E/ℚ)) (u : ℝ) :
    ∑ i, (allocate hζ hm h act p hp i σ).eval u =
      (galRow hζ hm h act Z p σ).eval u := by
  rw [Fintype.sum_sum_type]
  simp only [allocate,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have he := put_total p.1 hp.1 (blank E) (actualUnit hζ hm h)
    (fun V => (V σ).eval u) (blank_eval σ u)
  rw [he,galRow_eval]
  simp only [rowValue,Price.lift,actualUnit,extensionTest,blend,JumpTest.sum_eval,
    JumpTest.scale_eval,mul_sum,mul_assoc]
  exact add_comm _ _

include ht in
theorem allocate_fee :
    ∑ i, (portion i)⁻¹ * fee hζ t (allocate hζ hm h act p hp i) =
      reward hζ hm h act t Z (smallLeaves (Bool × Cell X) Z) p := by
  rw [Fintype.sum_sum_type]
  simp only [allocate,portion,one_div,inv_inv,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← mul_sum,put_total p.1 hp.1 (blank E) (actualUnit hζ hm h) (fee hζ t) (blank_fee hζ ht)]
  simp only [reward,mul_sum,mul_assoc]

theorem unit_binary (a : Bool × Cell X) (σ : Gal(E/ℚ)) {u : ℝ} (hu : 0 < u) :
    (actualUnit hζ hm h a σ).eval u = 0 ∨ (actualUnit hζ hm h a σ).eval u = 1 := by
  unfold actualUnit Price.lift
  rw [unitTest_eval (j:=Cyclotomic.expo hζ σ) hm h a (Price.tag hζ hm σ).property hu.le,unitProfile,Pair.move,Pair.profile]
  generalize label M _ = r
  rcases Shift.binary r (firstSlope M a.2) (lastSlope M a.2) u with e|e <;> simp [e]

include hp in
theorem core_binary (hi : Function.Injective act)
    (σ : Gal(E/ℚ)) {u : ℝ} (hu : 0 < u) :
    let v := (blend (galSingle act) p.2 σ).eval u
    v = 0 ∨ v = 1 := by
  simp only [blend,JumpTest.sum_eval,JumpTest.scale_eval,single_eval _ _ _ hu]
  by_cases he : ∃ s : J × Cell X, matchesSlot act σ u s
  · obtain ⟨s,hs⟩ := he
    rw [sum_eq_single s]
    · unfold matchesSlot at hs
      rw [ite_eq_left hs,mul_one]
      have hh := hp.2 s
      rcases Nat.eq_zero_or_pos (p.2 s) with e|e
      · simp [e]
      simp [show p.2 s = 1 by omega]
    · intro z _ hz
      have hn : ¬matchesSlot act σ u z := fun h => hz (hs.only act hi hu h)
      unfold matchesSlot at hn
      rw [ite_eq_right hn,mul_zero]
    simp
  have hn (s : J × Cell X) : ¬matchesSlot act σ u s := fun h => he ⟨s,h⟩
  unfold matchesSlot at hn
  left
  exact sum_eq_zero fun s _ => by rw [ite_eq_right (hn s),mul_zero]

theorem allocate_binary (hi : Function.Injective act) (i : Parts X Z)
    (σ : Gal(E/ℚ)) {u : ℝ} (hu : 0 < u) :
    let v := (allocate hζ hm h act p hp i σ).eval u
    v = 0 ∨ v = 1 := by
  cases i with
  | inl j => exact core_binary act p hp hi σ hu
  | inr j =>
    simp only [allocate,putLeaf,Function.extend_def]
    split
    · exact unit_binary hζ hm h _ σ hu
    simp [blank_eval]

end
end Erdos137.Up
#print axioms Erdos137.Up.allocate_value
#print axioms Erdos137.Up.allocate_fee
#print axioms Erdos137.Up.allocate_binary
