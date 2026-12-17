import UpClusterLevel

namespace Erdos137.Up
open Erdos137.Scalar Erdos137.Scalar.Sink Erdos137.Relative Erdos137.Shift.Band Erdos137.Price
open NumberField Finset Module Erdos137.Scalar.Sink.Cyclotomic
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] {M X Z r q : ℕ} [NeZero M]
  {ζ : E} {hζ : IsPrimitiveRoot ζ M} {hm : M.Prime} {hf : (X:ℝ) < M-1}
  [Field F] [NumberField F] [Algebra F E]
  [IsGalois ℚ E] [IsGalois F E] {hF : finrank ℚ F = 2}
  {Y : ℝ} {A : Gal(E/F) × Bool → Matrix (Fin 2) (Fin 2) E} {hd : ∀ j, (A j).det ≠ 0}
  {p : (family hζ hm hf hF Y A hd).Table} {Q : Boards hζ hm hf hF Y Z}
  (d : Display hζ hm hf hF Y A hd r q True p Q)
  (w k : ℕ) (hw : 2*Z ≤ k*w) (t : ℝ) (ht : (X:ℝ) ≤ t)

set_option maxHeartbeats 1600000

include d ht in
theorem counted (σ : Gal(E/ℚ)) {u : ℝ} (hu : 0 < u) :
    let C := family hζ hm hf hF Y A hd
    let act := fun i (j : C.J i) => baseEquiv hF ((C.slice i).label j)
    let n := 2*(r*q)
    let V := entry hζ hm hf C (fun i => i.val) act Q r n w k t
    let U := exitRow hζ hm hf C (fun i => i.val) act Q r n w k t
    ∀ a, (cutVal t σ u (V a):ℝ) = observe t (V a) σ u ∧
         (cutVal t σ u (U a):ℝ) = observe t (U a) σ u := by
  intro C act n V U a
  have he (z : ℕ) (b : Label (C.J a.1) X) :=
    read_tag hζ hm (a:=a.1.val) (act a.1) (C.slice a.1).side
      (injective_action hζ hF a.1) (orient_action hζ hm hf hF Y A hd a.1) ht b σ hu z
  simp only [cutVal,V,U,entry,exitRow,startRow,endRow,he,Nat.floor_natCast,and_self]

variable (hζ hm hf hF Y A hd Q r q) in
theorem cluster_empty (σ : Gal(E/ℚ)) (u : ℝ) (m : ℕ) (i : Clusters hζ)
    (he : ¬ ∃ s : Fiber hζ hF i × Cell X, matchesSlot (action hζ hF i) σ u s) :
    clusterLevel r q hζ hm hf hF Y A hd Q t σ u m i = 0 := by
  unfold clusterLevel
  simp only [slot,dite_eq_right he,inlet_ext,sum_const_zero]

include d hw ht in
theorem outside_orders (σ : Gal(E/ℚ)) {u : ℝ} (hu : 0 < u) (hx : (X:ℝ) ≤ u)
    (f : ℝ → ℝ) (hf0 : f 0 = 0) :
    let C := family hζ hm hf hF Y A hd
    let act := fun i (j : C.J i) => baseEquiv hF ((C.slice i).label j)
    let n := 2*(r*q)
    let V := entry hζ hm hf C (fun i => i.val) act Q r n w k t
    let U := exitRow hζ hm hf C (fun i => i.val) act Q r n w k t
    (∑ a, (f (observe t (V a) σ u) - f (observe t (U a) σ u))) = 0 := by
  intro C act n V U
  have hc := counted d w k t ht σ hu
  have hz (m : ℕ) := roster_level d w k hw t ht σ hu m
  have he (m : ℕ) :
      (∑ a, (level m (cutVal t σ u (V a)) - level m (cutVal t σ u (U a)))) =
        ∑ _ : Fin 0, level m 0 := by
    rw [hz]
    simp only [Finset.univ_eq_empty,Finset.sum_empty]
    refine sum_eq_zero fun i _ => cluster_empty _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
    rintro ⟨s,hs⟩
    exact (not_lt.mpr hx) (hs.bounds _ hu).2
  have hh := transform _ _ (fun _ : Fin 0 => 0) he (fun z => f z) (by simpa using hf0)
  simp only [univ_eq_empty,sum_empty] at hh
  refine Eq.trans ?_ hh
  exact sum_congr rfl fun x _ => congrArg₂ (· - ·) (congrArg f (hc x).1.symm) (congrArg f (hc x).2.symm)

end
end Erdos137.Up
#print axioms Erdos137.Up.counted
#print axioms Erdos137.Up.outside_orders
