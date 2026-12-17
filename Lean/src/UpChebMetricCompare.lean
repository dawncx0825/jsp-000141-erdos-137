import UpChebMetricOrder

namespace Erdos137.Price.D5
open NumberField Finset Matrix Erdos137.Relative Erdos137.Up
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Transcendence.Arith Erdos364.Relative
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra F E]
  {J γ : Type} [Fintype J] [Fintype γ] [DecidableEq J] [DecidableEq γ]
  {n : ℕ} (o : Option J → ℕ)
set_option linter.unusedSectionVars false

def paceDepth (γ : Type) (n : ℕ) (top : Option J → ℝ) (H : ℝ) :
    γ ⊕ Coordinates n J → ℝ :=
  Sum.elim (fun _ => H) (fun x => top (part x))

def feeAt (w ν : γ ⊕ Coordinates n J → ℝ) (c : ℝ) := ∑ i, w i * (ν i + c)

theorem flag_difference (f : Flag F) (top : Option J → ℝ) (H : ℝ)
    (ν : γ ⊕ Coordinates n J → ℝ) (c : ℝ) :
    feeAt (panelDepth top H n f γ) ν c - feeAt (paceDepth γ n top H) ν c =
      f.w * ∑ i : Fin (n+1), centered n i.val * ν (.inr (.inl i)) := by
  unfold feeAt
  rw [← sum_sub_distrib,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [panelDepth,paceDepth,Sum.elim_inl,Sum.elim_inr,part,sub_self,
    sum_const_zero,zero_add,add_zero]
  have hc : (∑ i : Fin (n+1), centered n i.val) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (centered n),centered_sum]
  rw [← add_zero (f.w * _),← mul_zero (f.w * c),← hc,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by unfold weightedTop centered; ring

theorem pace_sum (ho : Function.Injective o) (top : Option J → ℝ) (H : ℝ)
    (ν : γ ⊕ Coordinates n J → ℝ) :
    (∑ i, paceDepth γ n top H i * ν i) = H * (∑ i, ν (.inl i)) +
      ∑ a, top a * ∑ i, if pureKey γ n o i = o a + 1 then ν i else 0 := by
  rw [Fintype.sum_sum_type,mul_sum]
  refine congrArg₂ (· + ·) rfl ?_
  simp only [Fintype.sum_sum_type,pureKey,Sum.elim_inl,Sum.elim_inr,paceDepth,
    Nat.succ_ne_zero,show ∀ l : ℕ, ¬ 0 = l+1 from fun _ => Nat.zero_ne_add_one _,
    ite_false,sum_const_zero,zero_add,Nat.add_right_inj,ho.eq_iff]
  simp [Fintype.sum_option,part,mul_sum,ho.eq_iff]

theorem price_same (ho : Function.Injective o) (top : Option J → ℝ) (H : ℝ)
    (A B : Matrix (γ ⊕ Coordinates n J) (γ ⊕ Coordinates n J) ℂ)
    (ν μ : γ ⊕ Coordinates n J → ℝ)
    (hv : Tracks A (hotKey o γ n) ν) (hm : Tracks B (pureKey γ n o) μ)
    (he : ∀ l, firstLog A (hotKey o γ n) (start n l) =
      firstLog B (pureKey γ n o) (l+1)) (c : ℝ) :
    feeAt (paceDepth γ n top H) ν c = feeAt (paceDepth γ n top H) μ c := by
  have h (l) : (∑ i, if pureKey γ n o i < l+1 then ν i else 0) =
      ∑ i, if pureKey γ n o i < l+1 then μ i else 0 := by
    rw [hm,← he,← hv]
    exact sum_congr rfl fun i _ => by simp only [hot_cut]
  have h₀ : (∑ i, ν (.inl i)) = ∑ i, μ (.inl i) := by
    simpa [pureKey,Fintype.sum_sum_type] using h 0
  have hb (a) : (∑ i, if pureKey γ n o i = o a+1 then ν i else 0) =
      ∑ i, if pureKey γ n o i = o a+1 then μ i else 0 := by
    have step (r : γ ⊕ Coordinates n J → ℝ) (i) :
        (if pureKey γ n o i = o a+1 then r i else 0) =
          (if pureKey γ n o i < o a+1+1 then r i else 0) -
          (if pureKey γ n o i < o a+1 then r i else 0) := by
      split_ifs <;> first | omega | ring
    simp only [step,sum_sub_distrib,h]
  simp only [feeAt,mul_add,sum_add_distrib,pace_sum o ho,h₀,hb]

end
end Erdos137.Price.D5
#print axioms Erdos137.Price.D5.price_same
