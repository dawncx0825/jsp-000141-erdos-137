import UpPolarPaid
namespace Erdos137.Calibration
open Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset Matrix
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {c : Cut}
  {K : Type} [Field K] [NumberField K] {p : Nat.Primes} {b : Budget p} {P : Prism p K}
  (T : Jets.Frame L P b)
  {X : Type} [Finite X] [Nonempty X] {A₀ : Env X}
  {Y : Type} [Finite Y] [Nonempty Y] {A : Env Y}
  {κ H : ℝ} {B D : Band} (C : Chart b κ B H)
  {t d e m : ℝ}


open Erdos137.Scalar.Frame.Clear
variable {n : ℕ} {o : ℝ} {r : ℕ → ℝ} {k : ℕ} {i : Fin n}
  {S : Type} [Field S] [Finite S] {J : Matrix (Fin n) (Fin n) S} {a : Fin n → S}
  {F R : Read L (fun _ => A₀.prod A)} {V : Read L (fun _ => A)}
  (Φ : (Fin n → S) →ₗ[S] (X → S))
  (Ψ : (Fin n → S) →ₗ[S] (Y → S))


def GateAt (V : Read L (fun _ => A)) (c : Cut) (d : ℝ) (f : Y → S) :=
  ∀ W : World L, ∀ x, W.Sees V x → ∀ t, t ≤ d → W.Has (gate L c t S) (fun l z => f (x l z))

theorem ExactAt.project {f : Y → 𝓞 K} (hv : ExactAt V c t f) (π : 𝓞 K →+ S) :
    GateAt V c t (π ∘ f) :=
  fun W x hx _ ht => ((hv W x hx).mono ht).send_exact (fun _ => π)

theorem residue_attached (h : residueMatch J r i a k)
    (hd : DepthRange o H r)
    (hf : ∀ v, A₀.Typed c.J (Φ v)) (hg : ∀ v, A.Typed c.J (Ψ v))
    (hp : ∀ j : Fin n, GateAt F c (o+r (j.val+1)) (fun z => Φ (J j) z.1))
    (hy : ∀ j, GateAt F c (o+r 0) (fun z => Ψ (Pi.single j 1) z.2))
    (hr : ∀ j, GateAt R c (back o r j) (coupled (Φ (J j)) (Ψ (Pi.single j 1))))
    (hv : ∀ j, GateAt V c (mid o r) (Ψ (Pi.single j 1))) :
    Attached F R V (fun x => gateRead c L A (Ψ a) (mid o r+x*heightGain r k i)) := by
  have ht := coupled_typed c (hf (a ᵥ* J)) (hg a)
  refine ⟨_,_,_,gate_cross c (hf (a ᵥ* J)) (hg a)
    (hd.go k) (hd.rev i) hd.middle depths_equal,?_,?_,?_⟩
  · refine gate_le ht fun W x hx => ?_
    let φ := viewMap Φ (W:=W) (fun t z => (x t z).1)
    let ψ := viewMap Ψ (W:=W) (fun t z => (x t z).2)
    have h₁ := gate_forward φ J h (fun j hj => hp j W x hx (o+r k)
      (add_le_add le_rfl (hd.order hj)))
    have h₂ := combine_gate ψ a (fun j _ => hy j W x hx (o+r k)
      (add_le_add le_rfl (hd.order (Nat.zero_le _))))
    exact h₁.add h₂
  · refine gate_le ht fun W x hx => ?_
    let φ := viewMap Φ (W:=W) (fun t z => (x t z).1)
    let ψ := viewMap Ψ (W:=W) (fun t z => (x t z).2)
    let L₀ := φ.comp (Matrix.mulVecLin Jᵀ) + ψ
    have hu : W.Has (gate L c (back o r i) S) (L₀ a) := by
      refine combine_gate _ a fun j hj => ?_
      have hij : i ≤ j := le_of_not_gt fun hji => hj (h.1.2 _ hji)
      dsimp only [L₀,LinearMap.add_apply,LinearMap.comp_apply,Matrix.mulVecLin_apply]
      rw [Matrix.mulVec_transpose, Matrix.single_one_vecMul]
      exact hr j W x hx _ (add_le_add le_rfl (sub_le_sub_left (hd.order (Nat.succ_le_succ hij)) _))
    dsimp only [L₀,LinearMap.add_apply,LinearMap.comp_apply,Matrix.mulVecLin_apply] at hu
    rw [Matrix.mulVec_transpose] at hu
    exact hu
  simp only [zero_mul,add_zero]
  exact gate_le (hg _) fun W x hx =>
    combine_gate (viewMap Ψ (W:=W) x) a (fun j _ => hv j W x hx _ le_rfl)

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.residue_attached
#print axioms Erdos137.Calibration.ExactAt.project
