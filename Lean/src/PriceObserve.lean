import PriceBand
import UpDecodeLevel

namespace Erdos137.Up
open Erdos137.Relative Erdos137.Shift Erdos137.Shift.Band Erdos137.Scalar.Sink
open Finset NumberField MeasureTheory
open scoped Classical
noncomputable section
variable {X M : ℕ} {E : Type} [Field E] [NumberField E] [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (h : (ZMod M)ˣ) {J : Type} [Fintype J] (act : J → Gal(E/ℚ))

theorem galRow_zero (Z : ℕ) (p : Tag (Bool × Cell X) (J × Cell X)) (σ : Gal(E/ℚ))
    (u : ℝ) (hu : 0 < u) (hu' : u < 1) :
    (galRow hζ hm h act Z p σ).eval u = 0 := by
  have he : (Price.lift hζ (extensionTest hm h p.1) σ).eval u = 0 :=
    (extensionProbe hm h p.1).zero _ (Price.tag hζ hm σ).property u hu hu'
  rw [galRow_eval,rowValue,he,zero_add]
  apply sum_eq_zero
  intro s _
  have hs : ¬matchesSlot act σ u s := fun hs => hu'.not_ge (hs.bounds act hu).1
  unfold matchesSlot at hs
  rw [single_eval _ _ _ hu,ite_eq_right hs,mul_zero]

end
end Erdos137.Up

namespace Erdos137.Price
open Real Finset NumberField Erdos137.Shift Pair Erdos137.Up MeasureTheory
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] {M : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) (v : FinPlace E) {X : ℝ} {D : ℕ}

theorem atLevel_ae (hx : 0 < X) :
    ∀ᵐ t : ℝ, ∀ (S : Actual E) (D : ℕ) (x : Branch E D),
      atLevel v X S t x = observe X S x.2 ((v.resPrime.val:ℝ)^x.1.val/t) := by
  have he : ∀ᵐ t : ℝ, ∀ s : ℕ, t ≠ (v.resPrime.val:ℝ)^s/X :=
    ae_all_iff.mpr fun s => volume.ae_ne _
  filter_upwards [he,volume.ae_ne 0] with t ht ht0
  intro S D x
  have h : (v.resPrime.val:ℝ)^x.1.val/t ≠ X := by
    intro h
    exact ht x.1.val ((eq_div_iff hx.ne').mpr (by rw [mul_comm,← (div_eq_iff ht0).mp h]))
  unfold atLevel sample observe
  simp only [le_iff_lt_or_eq,or_iff_left h]

variable [IsGalois ℚ E]

theorem observed_price (S : Actual E) (hx : 1 ≤ X)
    (hz : ∀ g u, 0 < u → u < 1 → (S g).eval u = 0)
    (hd : Nat.log v.resPrime.val ⌊X⌋₊ ≤ D) :
    Eval (1/(v.resPrime.val:ℝ)) 1
      (fun t => Scalar.contact (kernel hζ v (D:=D))
        (fun x => observe X S x.2 ((v.resPrime.val:ℝ)^x.1.val/t)))
      (atPlace hζ 1 X S v.mathlib) := by
  have h := band_price hζ v S hx hz hd
  have he : (fun t => Scalar.contact (kernel hζ v (D:=D)) (atLevel v X S t)) =ᵐ[volume]
      (fun t => Scalar.contact (kernel hζ v (D:=D))
        (fun x => observe X S x.2 ((v.resPrime.val:ℝ)^x.1.val/t))) := by
    filter_upwards [atLevel_ae v (zero_lt_one.trans_le hx)] with t ht
    exact congrArg _ (funext (ht S D))
  refine ⟨h.int.congr_ae (ae_restrict_of_ae he),?_⟩
  exact (intervalIntegral.integral_congr_ae (he.symm.mono fun _ hu _ => hu)).trans h.val

theorem cut_price (S : Actual E) (hx : 1 ≤ X)
    (hz : ∀ g u, 0 < u → u < 1 → (S g).eval u = 0)
    (hd : Nat.log v.resPrime.val ⌊X⌋₊ ≤ D)
    (hc : ∀ σ u, 0 < u → (cutVal X σ u S:ℝ) = observe X S σ u) :
    Eval (1/(v.resPrime.val:ℝ)) 1
      (fun t => Scalar.contact (kernel hζ v (D:=D))
        (fun x => (cutVal X x.2 ((v.resPrime.val:ℝ)^x.1.val/t) S : ℝ)))
      (atPlace hζ 1 X S v.mathlib) := by
  have hp : (1:ℝ) ≤ v.resPrime.val := by exact_mod_cast v.resPrime.prop.one_lt.le
  have hp0 := zero_lt_one.trans_le hp
  have hl : 1/(v.resPrime.val:ℝ) ≤ 1 := (div_le_iff₀ hp0).mpr (by rw [one_mul]; exact hp)
  have h := observed_price hζ v S hx hz hd
  have he : Set.EqOn (fun t => Scalar.contact (kernel hζ v (D:=D))
        (fun x => (cutVal X x.2 ((v.resPrime.val:ℝ)^x.1.val/t) S : ℝ)))
      (fun t => Scalar.contact (kernel hζ v (D:=D))
        (fun x => observe X S x.2 ((v.resPrime.val:ℝ)^x.1.val/t)))
      (Set.uIcc (1/v.resPrime.val:ℝ) 1) := by
    rw [Set.uIcc_of_le hl]
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht.1
    exact congrArg (Scalar.contact (kernel hζ v (D:=D))) (funext fun x => hc _ _ (by positivity))
  exact ⟨(intervalIntegrable_congr (he.mono Set.uIoc_subset_uIcc)).mpr h.int,
    (intervalIntegral.integral_congr he).trans h.val⟩

end
end Erdos137.Price
#print axioms Erdos137.Up.galRow_zero
#print axioms Erdos137.Price.cut_price
