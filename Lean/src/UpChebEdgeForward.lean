import UpChebEdgeMarked
import UpChebEdgeOffset
import UpChebEdgeLane
import UpChebMetricExtend
import UpPolarDualBill

namespace Erdos137.Calibration.Edge
open NumberField Finset Erdos137.Up OAI.NumberTheory.Beal Erdos137.Scalar.Frame
open Erdos137.Price Erdos137.Price.D5 Erdos137.Relative
open OAI.NumberTheory.Beal.Jets Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone WindowPrice Profile
open scoped Classical BigOperators
noncomputable section

theorem Legal.pad {K : Type} [Field K] [NumberField K] {m : ℕ} {B H : ℝ}
    {M : Factor K m} {h : Fin m → ℝ} (ht : Legal B H M h)
    (hB : 1 ≤ B) (hH : 0 ≤ H) :
    Legal B H (couple false M) (padHeight h) := by
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).mpr ?_,?_,pad_ordered H h hH ht.box⟩
  · rw [couple_det]
    exact (Matrix.isUnit_iff_isUnit_det _).mp ht.unit
  intro i τ j
  obtain ⟨i,rfl⟩ := (finSumFinEquiv (m:=m) (n:=m)).surjective i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m:=m) (n:=m)).surjective j
  rcases i with i|i <;> rcases j with j|j
  · simpa [couple] using ht.small i τ j
  · simpa [couple] using zero_le_one.trans hB
  · simpa [couple] using zero_le_one.trans hB
  · simpa [couple] using (legal_one (K:=K) (n:=m) hB hH).small i τ j

variable {E J σ : Type} [Field E] [NumberField E] [Fintype J] [DecidableEq J]
  [IsGalois ℚ E] {X Z M G : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
  {V U : J → Actual E} {fee : J → ℝ} {D : ∀ i, LeafData hζ t X Z (V i) (fee i)}
  (A : Arrangement hζ V U fee D) {n : ℕ}
  (e : Fin (Fintype.card (GraphIndex J (Coordinates n J) ⊕ Coordinates n J)) ≃
    (GraphIndex J (Coordinates n J) ⊕ Coordinates n J))
set_option quotPrecheck false
local notation "C₀" => Coordinates n J
local notation "I₀" => GraphIndex J (Coordinates n J)
local notation "rk" => Fintype.card ((I₀) ⊕ C₀)
local notation "r₂" => (rk+rk)
local notation "r₄" => (r₂+r₂)
local notation "N₀" => Fintype.card (Parts X Z)
local notation "q₀" => fun τ x => graphOrder (N:=Coordinates n J) (fun j => A.orders j τ x)
local notation "slots₀" => Gal(E/ℚ) × ↥A.m.s
local notation "b₀" => fun j => (packet hζ 1 t (V j)).B / (Module.finrank ℚ E:ℝ)

variable (D₀ : ℝ) (J₀ : Grid G σ t)
  (r : (E →+* ℂ) → ℝ) (hr : ∀ τ, 0 < r τ)
  (p : Fin G) (s : σ)

local notation "C" => marked A e D₀ J₀ r hr
local notation "sz" => fun τ => jointSizes (baseSizes E C₀ b₀ τ ∘ e) (Real.exp (-D₀))
local notation "wd" => (fun _ : Fin G => r₄)
set_option maxHeartbeats 2500000

theorem marked_bill [NeZero r₄] (L : Factor E r₂) (h : Fin r₂ → ℝ) (d : History G σ) (Y : Fin G → Factor E r₄)
    (hY : Y p = couple false L) (hu : ∀ i, IsUnit (Y i)) (k : ℕ) :
    let d' := Function.update d p (some s)
    mainBill (padHeight h) (fun j =>
      offsetPrice (m:=wd) Y ((C).ledger d') (C).N (C).r ((C).scale d') p k +
      ∑ τ, gamma (m:=wd) Y ((C).scale d') τ p j)
      (localJet (m:=wd) Y ((C).ledger d') (C).N p) =
    mainBill h (rowRate L (sz) ((C).offset p k)) (physicalJet A.m q₀ N₀ e L) := by
  let d' := Function.update d p (some s)
  dsimp only
  rw [Menu.offset_eq _ _ _ _ hu]
  have hg : (fun i => (C).offset p k + ∑ τ, gamma (m:=wd) Y ((C).scale d') τ p i) =
      gainFull (couple false L) (fun τ => jointSizes ((sz) τ) 1) ((C).offset p k) := by
    funext i
    unfold gainFull
    refine congrArg (_ + ·) (sum_congr rfl fun τ _ => ?_)
    unfold gamma fronts
    simp only [hY,d',marked_scale]
    rfl
  rw [hg,pure_bill]
  have he : (fun i : Fin r₂ => localJet (m:=wd) Y ((C).ledger d') (C).N p (i.castAdd r₂))
       = physicalJet A.m q₀ N₀ e L :=
    funext (marked_pivot A e D₀ J₀ r hr d p s L Y hY)
  rw [he]
  rfl

theorem forward_extension [NeZero r₄] (L : Factor E r₂) (h : Fin r₂ → ℝ)
  {Λ : Type} [Fintype Λ] [Nonempty Λ] [Profiles] {b : ℕ} {B H : ℝ}
  (P : History G σ → Packets E Λ G r₄ b) (W : WindowPrice.System E) (k : Λ → ℕ)
  (x : State E σ G r₄) (D₁ : ℝ)
    (u : Fin r₄) (hx : Valid B H p.val x) (ht : Legal B H L h)
    (hB : 1 ≤ B) (hH : 0 ≤ H) (hb : 0 < b) (hw : 0 < (P (x.basal p s).history).ω) :
    Extension (child B H) State.step ((C).rates k) (pay P W) D₁ p.val x 0 (fun l =>
      Packets.laneValue W x p D₁ (padHeight h) (P (x.basal p s).history) u (x.install p s (couple false L) (padHeight h)).mat l -
      Packets.laneValue W x p D₁ 0 (P (x.basal p s).history) u x.mat l -
      mainBill h (rowRate L (sz) ((C).offset p (k l))) (physicalJet A.m q₀ N₀ e L)) := by
  have hy := hx.install (p:=p) (s:=s) rfl (ht.pad hB hH)
  have he := lane_extension P W (C) k x p s (couple false L) D₁ (padHeight h)
    u hx (ht.pad hB hH) hb hw
  have hbill := marked_bill A e D₀ J₀ r hr p s L h x.history (x.install p s (couple false L) (padHeight h)).mat
    (x.mat_eq ..) (fun i => (hy.test i).unit)
  simp_rw [← hbill]
  exact he

end
end Erdos137.Calibration.Edge
#print axioms Erdos137.Calibration.Edge.marked_bill
#print axioms Erdos137.Calibration.Edge.forward_extension
