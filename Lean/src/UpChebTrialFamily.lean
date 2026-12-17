import UpChebTrialSplit
import UpChebSweepPrior
import UpChebSweepDigits
namespace Erdos137.Calibration.Edge
open NumberField Finset Erdos137.Scalar.Frame Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone WindowPrice Profile
open scoped Classical BigOperators
noncomputable section
set_option quotPrecheck false
variable {K X Y Λ σ : Type} [Field K] [NumberField K] {n b G : ℕ}
    {α β : Type} [IsGalois ℚ K] [Profiles]
    {P : History G σ → Packets K Λ G (n+n) b}
    {C : Menu K α β σ G (n+n)} {k : Λ → ℕ}
    {B H D top cap : ℝ} {m : SweepScale C k B top cap}
    {a : History G σ} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {A : Env X} {Z : Env Y} {p : Fin G} {t : Fin (n+n)}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
local notation "Rows" => OtherWords (m:=fun _ : Fin G => n+n) p t
local notation "ix" => twinIndex p t
local notation "wd" => fun _ : Fin G => n+n
namespace Trial

theorem pure_iff (T : Test K A) {f : Y → X} (h : Z.Local A f) :
    (T.pull h).Pure ↔ T.Pure := by
  induction T using Test.induct2 <;> simp_all [Test.Pure]

namespace Blocks
variable {r : RawPacket C k P m a} (V : Blocks p t A Z r)

theorem pure (j : Λ) : (V.S j).Pure ∧ (V.T j).Pure := by
  have h := r.pure j
  rw [V.tests,pure_iff,pairedTest] at h
  have h := (Test.all_add ..).mp h
  exact ⟨(pure_iff _ _).mp h.1,(pure_iff _ _).mp h.2⟩
end Blocks

variable {x : State K σ G (n+n)}
    {R : ∀ i : σ, RawPacket C k P m (x.basal p i).history}
    (U : ∀ i, Blocks p t A Z (R i)) (s : σ)
local notation "F₁" => fun i => (U i).split
local notation "Q₁" => Split.neighbors F₁ s

theorem congruent (i : σ) :
    Nonempty (Grouping (P (x.basal p i).history) ((Q₁) (x.basal p i).history)) := by
  rw [Split.neighbors_at]
  exact ⟨(U i).grouping⟩

def regroup (i : σ) : RawPacket C k (Q₁) m (x.basal p i).history :=
  (R i).regroup (congruent U s i).some (by
    intro l
    rw [Split.neighbors_at]
    exact RowProgram.paired_pure _ _ ((U i).pure l).1 ((U i).pure l).2)

theorem shared [NeZero b]
    (cuts : ∀ i, (P (x.basal p i).history).c = (P (x.basal p s).history).c)
    (equal : ∀ i u d y, (U i).blank u d y = (U s).blank u d y)
    (tests : ∀ i, (U i).T = (U s).T) (i : σ) :
    (U i).split.Shared (U s).split := by
  refine ⟨cuts i,?_,tests i,?_⟩
  · have h : (U i).blank = (U s).blank := funext fun u => funext fun d => funext (equal i u d)
    change (fun u => lin ((U i).blank u)) = (fun u => lin ((U s).blank u))
    rw [h]
  · change (P (x.basal p i).history).ω = (P (x.basal p s).history).ω
    rw [← (R i).mass 0,← (R s).mass 0,cuts]

variable [NeZero n] [Fintype σ] [Nonempty σ]
theorem prior (hx : Valid B H p.val x) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (htop : D+G*H+H ≤ top) (j : Λ) :
    Half.PriorReads p t x D H F₁ s C m.v (k j) j :=
  Half.prior p t x D H F₁ s C j (Q₁) k m hx hD hH htop
    (Split.neighbors_at F₁ s x s) (regroup U s s)

def digits
    (hweight : ∀ τ (i : Fin n), C.weight τ p (Fin.natAdd n i) = 0)
    (hscale : ∀ τ (i : Fin n), C.scale (x.basal p s).history τ p (Fin.natAdd n i) = 1) :
    Half.Digits p t x F₁ s C := by
  let d := Half.lanes p t
  let box := fun a : Rows × Fin n => (R s).X (ix (a.1,.inr a.2))
  let E := Equiv.piCongrLeft box d.symm
  let z := fun (u : Fin b) (w : Word (Half.width p n)) =>
    (R s).z u (ix ((d.symm w).1,.inr (d.symm w).2))
  refine Half.digits p t x F₁ s C (Q₁) k m (Split.neighbors_at F₁ s x s)
    (regroup U s s) hweight hscale (fun w => box (d.symm w))
    ((U s).right.trans E.symm) z ?_
  intro u w y
  have h := Half.repack_datum p t ((U s).split.g u) (d.symm w)
  change datum (m:=Half.width p n) _ (d (d.symm w)) = _ at h
  rw [Equiv.apply_symm_apply] at h
  rw [h]
  change lin ((U s).blank u) (Pi.single (d.symm w) 1) y =
    (R s).z u _ (E.symm ((U s).right y) w)
  rw [single]
  have he : (U s).right y (d.symm w) = E.symm ((U s).right y) w := by
    have hh := Equiv.piCongrLeft_apply_apply box d.symm (E.symm ((U s).right y)) w
    change E (E.symm ((U s).right y)) (d.symm w) = _ at hh
    rw [Equiv.apply_symm_apply] at hh
    exact hh
  unfold Blocks.blank
  rw [he]

end Trial
end
end Erdos137.Calibration.Edge
open Erdos137.Calibration.Edge.Trial
#print axioms Blocks.pure
#print axioms shared
#print axioms prior
#print axioms digits
