import UpOutside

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

include d hw ht in
theorem inside_orders (σ : Gal(E/ℚ)) {u : ℝ} (hu : 1 ≤ u) (hx : u < X)
    (f : ℝ → ℝ) (hf0 : f 0 = 0) :
    let C := family hζ hm hf hF Y A hd
    let act := fun i (j : C.J i) => baseEquiv hF ((C.slice i).label j)
    let n := 2*(r*q)
    let V := entry hζ hm hf C (fun i => i.val) act Q r n w k t
    let U := exitRow hζ hm hf C (fun i => i.val) act Q r n w k t
    (∑ a, (f (observe t (V a) σ u) - f (observe t (U a) σ u))) =
      ∑ j ∈ range (n+1), f (order n (Trace.carry u)
        (if selected F σ then Mixed.profile (1/u) else 0) j) := by
  intro C act n V U
  let i := owner hζ σ
  let j : Fiber hζ hF i := ⟨(baseEquiv hF).symm σ,by rw [Equiv.apply_symm_apply]⟩
  have hj : action hζ hF i j = σ := (baseEquiv hF).apply_symm_apply σ
  let s := (j,currentCell hu hx)
  let B := (C.slice i).setting (C.A i) (C.det i)
  let a := clipped (r*q) (B.t s) (B.a s) (r*q) (r*q)
  have hp := zero_lt_one.trans_le hu
  have hσ (m : ℕ) :
      (∑ x, (level m (cutVal t σ u (V x)) - level m (cutVal t σ u (U x)))) =
        ∑ l, level m (a l) := by
    rw [roster_level d w k hw t ht σ hp m,sum_eq_single i]
    · have hh := cluster_core d t i s hp (inside_current hu hx) m
      change clusterLevel _ _ _ _ _ _ _ _ _ _ _ (action hζ hF i j) u m i = _ at hh
      rw [hj] at hh
      exact hh
    · intro b _ hb
      refine cluster_empty _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
      rintro ⟨z,hz,_⟩
      exact hb (z.1.property.symm.trans (congrArg (owner hζ) hz))
    · simp
  have hc := counted d w k t ht σ hp
  have hh := transform _ _ a hσ (fun z => f z) (by simpa using hf0)
  refine Eq.trans ?_ (hh.trans ?_)
  · exact sum_congr rfl fun x _ => congrArg₂ (· - ·) (congrArg f (hc x).1.symm) (congrArg f (hc x).2.symm)
  rw [← Fin.sum_univ_eq_sum_range]
  obtain ⟨h1,h2⟩ := (C.slice i).profile (C.A i) (C.det i) hF s hu (inside_current hu hx)
  have ha : (B.a s:ℝ) = if selected F σ then Mixed.profile (1/u) else 0 := by
    rw [← hj]
    exact h2
  refine sum_congr rfl fun l _ => congrArg f ?_
  exact (clipped_final (r*q) (B.t s) (B.a s) (B.cap s) l).trans
    (by change order n (B.t s) (B.a s) l.val = _; rw [ha]; exact congrArg (fun x => order n x (if selected F σ then Mixed.profile (1/u) else 0) l.val) h1)

end
end Erdos137.Up
#print axioms Erdos137.Up.inside_orders
