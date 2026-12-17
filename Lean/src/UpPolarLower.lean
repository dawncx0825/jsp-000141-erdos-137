import UpPolarCooling
import UpTensorTransfer
namespace Erdos137.Calibration
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Profile
open scoped Classical BigOperators Topology
noncomputable section
variable {K X Y σ : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
    [Finite Y] [Nonempty Y] {A : Env X} {B : Env Y}
   [Profiles] (P : WindowPrice.System K) (v : FinPlace K)


variable [Fintype σ] [Nonempty σ]
  (F R : σ → Test K (A.prod B)) (D : σ → Test K A) (V H : Test K B)
  (b : ℝ)

def SweepWitness {κ : ℝ} (L : ScaledModel v κ) :=
  ∃ (T : σ → Read L.series (fun _ => A.prod B)),
    (∀ i, Read.Interp (1/2) ((F i).read L) ((R i).read L) (T i)) ∧
    (∀ i, ((D i).read L).left (fun _ => B) ≤ T i) ∧
    (∀ i, (V.read L).right (fun _ => A) ≤ T i) ∧
    ∃ (n : ℕ) (w : Fin n → Read L.series (fun _ => B)) (s : Fin n → Asymptotic L.U),
      H.read L ≤ V.read L ⊔ univ.sup w ∧
      (∑ i, s i) ≤ Asymptotic.const L.U b ∧
      ∀ i, Pool (fun j => (F j).read L) (fun j => (R j).read L) (V.read L)
        (fun Z => (Z ⊔ w i).cost - Z.cost ≤ s i)

theorem price_lower (hf : ∀ i, (F i).Pure) (hr : ∀ i, (R i).Pure)
    (hd : ∀ i, (D i).Pure) (hv : V.Pure) (hh : H.Pure)
    (hw : ∀ κ > 0, ∀ L : ScaledModel v κ, SweepWitness v F R D V H b L) :
    P.C.cost H - b ≤
      ∑ i : σ, (Fintype.card σ:ℝ)⁻¹ *
        (1/2 * P.C.cost (F i) + 1/2 * P.C.cost (R i) - P.C.cost (D i)) := by
  have hu := average_cooling P v F R D V H b hf hr hd hv hh (by
    intro κ hk L
    obtain ⟨T,hT,hD,hV,n,w,s,hH,hs,hp⟩ := hw κ hk L
    exact (sub_le_sub (Read.cost_mono hH) le_rfl).trans
      ((Pool.total hT (fun j => (D j).read L) hD hV w s hp).trans
        (add_le_add hs le_rfl)))
  have he : (∑ _i : σ, (Fintype.card σ:ℝ)⁻¹ * P.C.cost V) = P.C.cost V := by
    rw [← Finset.sum_mul]
    simp [nsmul_eq_mul,Fintype.card_ne_zero]
  simp only [mul_sub,sum_sub_distrib,he] at hu ⊢
  linarith

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.price_lower
