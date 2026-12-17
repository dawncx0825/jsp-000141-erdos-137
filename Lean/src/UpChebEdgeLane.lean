import UpChebEdgeSelect

namespace Erdos137.Calibration.Edge
open NumberField Finset Erdos137.Scalar.Frame Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone WindowPrice Profile
open scoped Classical BigOperators
noncomputable section

variable {K σ Λ α β : Type} [Field K] [NumberField K] {G n b : ℕ}
  [IsGalois ℚ K] [Profiles] (P : History G σ → Packets K Λ G n b)
  (W : WindowPrice.System K)
  (C : Menu K α β σ G n) (k : Λ → ℕ)
  (x : State K σ G n) (p : Fin G) (s : σ) (M : Factor K n)
  (D : ℝ) (h : Fin n → ℝ)
set_option quotPrecheck false
local notation "wd" => (fun _ : Fin G => n)
local notation "d₁" => (x.basal p s).history
local notation "M₁" => (x.install p s M h).mat
local notation "R₁" => C.ledger d₁
local notation "S₁" => C.scale d₁

def Packets.laneValue (a : Packets K Λ G n b) (t : Fin n)
    (A : Fin G → Factor K n) (l : Λ) :=
  W.C.cost (laneTest (m:=wd) p t A a.c a.Φ a.typed (a.T l) D x.step h) /
    (b*a.ω*Fintype.card (OtherWords (m:=wd) p t))

variable [NeZero n] [Fintype Λ] [Nonempty Λ] {B H : ℝ}

set_option maxHeartbeats 1200000 in
theorem lane_extension (t : Fin n) (hx : Valid B H p.val x) (ht : Legal B H M h)
    (hb : 0 < b) (hw : 0 < (P d₁).ω) :
    Extension (child B H) State.step (C.rates k) (pay P W) D p.val x 0 (fun l =>
      Packets.laneValue W x p D h (P d₁) t M₁ l -
      Packets.laneValue W x p D 0 (P d₁) t x.mat l -
      mainBill h (fun j => offsetPrice (m:=wd) M₁ R₁ C.N C.r S₁ p (k l) +
        ∑ τ, gamma (m:=wd) M₁ S₁ τ p j) (localJet (m:=wd) M₁ R₁ C.N p)) := by
  have hz := hx.install (s:=s) (p:=p) rfl ht
  have h₀ := (hx.fresh p le_rfl).2
  let a := P d₁
  refine ⟨x.basal p s,x.install p s M h,child_intro rfl ht,expect_le univ_nonempty fun l _ => ?_⟩
  rw [Fintype.card_fin,hx.depth_insert rfl D,sub_nonpos]
  apply le_of_eq
  dsimp only [pay,Menu.rates,State.install,State.basal,Packets.laneValue]
  convert (lane_discrepancy (m:=wd) p t M₁ a.c a.Φ a.typed (a.T l) W D x.step
    R₁ C.N C.r S₁ hb hw (a.base l) (fun j => congrFun h₀ j) h (k l) x.mat
    (fun q => (hz.test q).unit) (fun q => (hx.test q).unit)
    C.pos (C.scale_pos _) (C.order _) (x.mat_ne p s M h)) using 1 <;> first | rfl | congr 7 <;> first | rfl | apply Subsingleton.elim

end
end Erdos137.Calibration.Edge
#print axioms Erdos137.Calibration.Edge.lane_extension
