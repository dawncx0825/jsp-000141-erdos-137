import UpChebEdgeRear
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
open Erdos137.Price.D5 Matrix
variable (F : Split K Λ A B b p t)
    (x : State K σ G (n+n)) (D : ℝ) (L Q : Factor K n) (r : ℕ → ℝ)
local notation "R" => F.program x D L Q r

variable (h : Fin n → ℝ) (l : Λ)

theorem left_pair (a : Fin b × Rows) (j : Fin n) :
    (R).jointMap a (couple false L (finSumFinEquiv (.inl j))) =
      firstOf ((R).Φ a) Y (L j) := by
  change (R).both a _ = _
  unfold RowProgram.both
  simp [couple]
  exact map_zero (lastOf ((R).Ψ a) X)

theorem right_pair (a : Fin b × Rows) (j : Fin n) :
    (R).jointMap a (couple false L (finSumFinEquiv (.inr j))) =
      lastOf ((R).Ψ a) X (basis j) := by
  change (R).both a _ = _
  unfold RowProgram.both
  have he : (fun i => (1 : Factor K n) j i) = basis j := by
    ext i
    simp [one_apply,basis,Pi.single_apply,eq_comm]
  simp [couple,he]
  exact map_zero (firstOf ((R).Φ a) Y)

set_option maxHeartbeats 1800000 in
theorem couple_lane (M : Fin G → Factor K (n+n)) (hm : M p = couple false L)
    (he : ∀ q, q ≠ p → M q = x.mat q) :
    laneTest (m:=wd) p t M F.c F.packets.Φ F.packets.typed
      (pairedTest (F.S l) (F.T l)) D x.step (padHeight h) =
      pairedTest ((R).xTest (F.S l) h) ((R).yTest (F.T l) 0) := by
  unfold laneTest pairedTest RowProgram.xTest RowProgram.yTest rowTest
  rw [map_add,map_add,add_add_add_comm (Test.pull _ (F.S l)) _ (Test.pull _ (F.T l))]
  apply congrArg (pairedTest (F.S l) (F.T l) + ·)
  simp only [map_sum,← sum_add_distrib,add_zero]
  refine sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp (finSumFinEquiv (m:=n) (n:=n)),Fintype.sum_sum_type]
  simp only [Test.tap,Test.pull_run,Cmd.pull]
  rw [sum_add_distrib]
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl fun j _ => ?_
    have h₁ := F.joint x D L Q r M he a.1 a.2
    simp only [padHeight,D5.transport,Function.comp_apply,Equiv.symm_apply_apply,
      Sum.elim_inl,Equiv.refl_apply]
    refine congrArg (fun t => Test.run (.tap t) ((R).d a + h j)) (Tap.ext rfl ?_ rfl)
    dsimp only
    rw [h₁,hm]
    exact F.left_pair x D L Q r a j
  · refine sum_congr rfl fun j _ => ?_
    have h₁ := F.joint x D L Q r M he a.1 a.2
    simp only [padHeight,D5.transport,Function.comp_apply,Equiv.symm_apply_apply,
      Sum.elim_inr,add_zero]
    refine congrArg (fun t => Test.run (.tap t) ((R).d a)) (Tap.ext rfl ?_ rfl)
    dsimp only
    rw [h₁,hm]
    exact F.right_pair x D L Q r a j

variable [Profiles] (W : WindowPrice.System K) (s : σ)

theorem lane_income (hx : x.mat p = 1) :
    Packets.laneValue W x p D (padHeight h) F.packets t
        (x.install p s (couple false L) (padHeight h)).mat l -
      Packets.laneValue W x p D 0 F.packets t x.mat l =
    (W.C.cost ((R).xTest (F.S l) h) - W.C.cost ((R).leftBase (F.S l))) / F.scale := by
  let M := (x.install p s (couple false L) (padHeight h)).mat
  have hne : ∀ q, q ≠ p → M q = x.mat q := x.mat_ne p s _ _
  have hc := F.couple_lane x D L Q r h l M (x.mat_eq ..) hne
  have hb := RowProgram.jointBase_lane p t (R) (F.S l) (F.T l) M x.mat
    F.c F.packets.Φ F.packets.typed D x.step rfl rfl
    (fun a => F.joint x D L Q r M hne a.1 a.2) hx hne
  change W.C.cost (laneTest (m:=wd) p t M F.c F.packets.Φ F.packets.typed
      (pairedTest (F.S l) (F.T l)) D x.step (padHeight h)) / F.scale -
    W.C.cost (laneTest (m:=wd) p t x.mat F.c F.packets.Φ F.packets.typed
      (pairedTest (F.S l) (F.T l)) D x.step 0) / F.scale = _
  erw [hc,hb,paired_cost,RowProgram.jointBase_cost,← sub_div,add_sub_add_right_eq_sub]

end Split
end
end Erdos137.Calibration.Edge
#print axioms Erdos137.Calibration.Edge.Split.couple_lane
#print axioms Erdos137.Calibration.Edge.Split.lane_income
