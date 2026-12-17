import UpChebEdgePair

namespace Erdos137.Calibration.Edge
open NumberField Finset Erdos137.Scalar.Frame Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone WindowPrice Profile
open scoped Classical BigOperators
noncomputable section
variable {K X Y Λ σ : Type} [Field K] [NumberField K] {n b G : ℕ}
  [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
  {A : Env X} {B : Env Y} {p : Fin G} {t : Fin (n+n)}
local notation "wd" => (fun _ : Fin G => n+n)
local notation "Rows" => OtherWords (m:=fun _ : Fin G => n+n) p t

namespace Split
set_option quotPrecheck false
variable (F : Split K Λ A B b p t)
    (x : State K σ G (n+n)) (D : ℝ) (L Q : Factor K n) (r : ℕ → ℝ)
local notation "R" => F.program x D L Q r

def scale := (b:ℝ) * F.ω * Fintype.card Rows

variable {α β : Type} [IsGalois ℚ K] [Profiles] [NeZero n] [Fintype Λ] [Nonempty Λ]
    (P : History G σ → Packets K Λ G (n+n) b) (W : WindowPrice.System K)
    (C : Menu K α β σ G (n+n)) (k : Λ → ℕ) (s : σ)
    {J H δ top : ℝ}
local notation "d₁" => (x.basal p s).history
local notation "h₀" => (fun i : Fin n => r (i.val+1))
local notation "h₁" => opposite (fun i : Fin n => r (i.val+1)) (r 0)
local notation "z₁" => x.install p s (dual Q L) h₁

set_option maxHeartbeats 520000 in
theorem rear_extension
    (hx : Valid J H p.val x) (hf : P d₁ = F.packets)
    (hJ : 1 ≤ J) (hH : 0 ≤ H) (hr : r 0 = H) (hh : h₀ ∈ orderedBox n H)
    (hm : ∀ (τ : K →+* ℂ) i j, ‖τ ((Q*L) i j:K)‖ ≤ J)
    (hb : 0 < b) (hw : 0 < F.ω)
    (V : (K →+* ℂ) → Fin n → ℝ) (hV : ∀ τ, C.scale d₁ τ p = doubled (V τ))
    (q : Fin n → ℕ) (hδ : 0 ≤ δ)
    (hγ : ∀ τ i, Real.log (lengthRow (stdFrame (dual Q L) τ (doubled (V τ))) (dualOrder n (.inl i))) ≤
      Real.log (lengthRow (stdFrame L τ (V τ)) i) + Real.log (q i) + δ)
    (hdp : ∀ i, DepthRange ((R).d i) top r) :
    Extension (child J H) State.step (C.rates k) (pay P W) D p.val x 0 (fun l =>
      W.C.cost ((R).reverse (F.S l) (F.T l)) / F.scale -
        (W.C.cost ((R).leftBase (F.S l)) / F.scale + W.C.cost ((R).yTest (F.T l) 0) / F.scale) -
        rearBill (r 0) h₀ (rowRate L V (C.offset p (k l)))
          (fun j => Module.finrank ℚ K * Real.log (q j)) -
        n*(r 0*(Module.finrank ℚ K*δ))) := by
  have ht : Legal J H (dual Q L) h₁ := by
    rw [hr]; exact legal_dual L Q _ hJ hH hh hm
  have hz := hx.install (s:=s) (p:=p) rfl ht
  have hu := fun i => (hz.test i).unit
  have h₀' := hx.fresh p le_rfl
  refine ⟨x.basal p s,z₁,child_intro rfl ht,expect_le univ_nonempty fun l _ => ?_⟩
  have hbox : ∀ j : Fin n, r (j.val+1) ∈ Set.Icc 0 (r 0) := hr.symm ▸ hh.2
  have hpc := RowProgram.paired_loss p t (R) (z₁).mat x.mat F.c D x.step rfl rfl
    (C.ledger d₁) C.N C.r (C.scale d₁) W (x.mat_eq ..) h₀'.1 (fun i => (hx.test i).unit) hu
    (x.mat_ne p s (dual Q L) h₁) (fun i => congrFun h₀'.2 i) C.pos (C.scale_pos _) (C.order _)
    V hV q hδ hγ hdp hbox hb hw F.packets.Φ F.packets.typed
    (F.joint x D L Q r _ (x.mat_ne p s (dual Q L) h₁)) (F.S l) (F.T l) (k l) (F.base l)
  dsimp only at hpc
  rw [Menu.offset_eq _ _ _ _ hu] at hpc
  rw [Fintype.card_fin,hx.depth_insert rfl D,sub_nonpos,sub_le_iff_le_add]
  unfold pay
  have he : (z₁).history = d₁ := rfl
  rw [he,hf]
  have hp₀ (i : Fintype (Fin G → Fin (n+n))) (a b : (Fin G → Fin (n+n)) → ℝ) :
      @price _ i a b = @price _ (@Pi.instFintype (Fin G) (fun _ => Fin (n+n))
        (fun a b => Classical.propDecidable (a = b)) (Fin.fintype G) (fun _ => Fin.fintype (n+n))) a b :=
    congrArg (fun I => @price _ I a b) (Subsingleton.elim _ _)
  rw [hp₀,hp₀ _ (expected (m:=wd) x.mat _ _ _ _ _) _] at hpc
  exact hpc

end Split
end
end Erdos137.Calibration.Edge
#print axioms Erdos137.Calibration.Edge.Split.rear_extension
