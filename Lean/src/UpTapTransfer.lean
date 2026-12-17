import UpTapFlag
import UpTapRows
namespace Erdos137.Taps
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real NumberField Filter Finset Cone ProbeCalculus WindowPrice Profile
open scoped Classical
noncomputable section
variable {K I : Type} [Field K] [NumberField K] [Fintype I]
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {W : World L.series} {c : Cut} {D : Band} {t : ℝ}

open Erdos137.Relative.Joint
namespace Bundle
variable {X : Type} {A : Env X} (Y : Bundle K I A)
  {J : Type} [Fintype J] (D' : Gal(K/ℚ) → J → Band)
  (M : Gal(K/ℚ) → J → Matrix I I K)
  {d : ℝ} (hd : 0 ≤ d) (hk : 0 < κ)

def star := Y.rows D' M (fun σ j => (D' σ j).hi * d)
  (fun σ j => mul_nonneg (D' σ j).hi_pos.le hd)

theorem star_eq :
    (Y.star D' M hd).test hk =
    Y.tests (fun σ j => (D' σ j).scale κ hk) M (fun σ j => (D' σ j).hi * d)
      (fun σ j => mul_nonneg (D' σ j).hi_pos.le hd) Y.top :=
  Y.rows_test .. 

theorem rebate :
    ((Y.star D' M hd).test hk).discount κ =
    Y.tests (fun σ j => (D' σ j).scale κ hk) M (fun σ j => (D' σ j).hi * d)
      (fun σ j => mul_nonneg (D' σ j).hi_pos.le hd) (Y.top - d) := by
  rw [Y.star_eq]
  have h (σ : Gal(K/ℚ)) (j : J) : κ * ((D' σ j).hi * d / (κ * (D' σ j).hi)) = d := by
    have := (D' σ j).hi_pos
    field_simp
  simp [tests,Test.win,win,h]

def rotated (H : Matrix I I (𝓞 K)) (w : I → ℝ) : Test K A :=
  ∑ i, Test.tap
    {cut := Y.cut
     x := fun a => ∑ k, H i k * Y.y a k
     typed := Y.typed.post (fun z => ∑ k, H i k * z k)
     m := 0} (Y.top + w i)

variable [Finite X] [Nonempty X]

theorem reduced {L : ScaledModel v 0} [L.WindowLaws] :
    (((Y.star D' M hd).test hk).discount κ).read L ≤ (Y.taps d).read L := by
  rw [Y.rebate]
  refine Read.le_iff.mpr fun W x hx => ?_
  exact (Y.seen _ _ _ _ hx.assigns _).mpr fun σ _ _ =>
    plain σ _ ((Y.tapped hx.assigns d).mp hx) (.inl rfl)

theorem in_flag [L.WindowLaws] (H : Matrix I I (𝓞 K)) (w : I → ℝ)
    (h : ∀ σ j, ∃ P : Matrix I I K, M σ j = P * conjugate σ H ∧
      ∀ i k u, (D' σ j).lo ≤ u → u ≤ (D' σ j).hi → v.abv (P i k) ≤ exp (u*w k)) :
    ((Y.star D' M hd).test hk).read L ≤ (Y.rotated H w).read L := by
  rw [Y.star_eq]
  refine Read.le_iff.mpr fun W x hx => ?_
  refine (Y.seen _ _ _ _ hx.assigns _).mpr fun σ j l => ?_
  obtain ⟨P,hP,hb⟩ := h σ j
  rw [hP]
  refine flagged hk σ H w P ?_ hb l
  have ha := hx.assigns
  simp only [rotated,Test.read_sum,World.sees_finset_sup,Test.read_tap,Tap.sees_read,
    ha,true_and,Finset.mem_univ,forall_true_left] at hx
  exact hx

end Bundle
end
end Erdos137.Taps
#print axioms Erdos137.Taps.Bundle.reduced
#print axioms Erdos137.Taps.Bundle.in_flag
