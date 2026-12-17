import UpReadIntegral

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

open Erdos137.Shift

def bandEval {G : Type} {X : ℕ} (f : ℝ → ℝ) (n : ℕ) (s : BandSlot G X) :=
  ∑ j ∈ range (n+1), f (order n (bandTrace s) (bandOrder s) j)

include d hw ht in
theorem read_orders (hx : 1 ≤ (X:ℝ)) (f : ℝ → ℝ) (hf0 : f 0 = 0)
    (P : JumpTest → ℝ) (hp : readsAt f P t) (g : Gal(E/F) × Bool) :
    let C := family hζ hm hf hF Y A hd
    let act := fun i (j : C.J i) => baseEquiv hF ((C.slice i).label j)
    let n := 2*(r*q)
    let V := entry hζ hm hf C (fun i => i.val) act Q r n w k t
    let U := exitRow hζ hm hf C (fun i => i.val) act Q r n w k t
    (∑ a, (P (V a (baseEquiv hF g)) - P (U a (baseEquiv hF g)))) =
      ∑ c : Cell X, cellMass c * bandEval f n (g.1,g.2,c) := by
  intro C act n V U
  refine read_integral hx ht V U _ f P hp _ ?_ ?_
  · intro u hu hu'
    obtain ⟨h1,h2⟩ := band_value hF (g.1,g.2,currentCell hu hu') hu (inside_current hu hu')
    rw [inside_orders d w k hw t ht _ hu hu' f hf0,bandEval,h1,h2]
    rfl
  exact fun u h => outside_orders d w k hw t ht _ (zero_lt_one.trans_le (hx.trans h)) h f hf0

include d hw ht in
theorem sum_orders (hx : 1 ≤ (X:ℝ)) (f : ℝ → ℝ) (hf0 : f 0 = 0)
    (P : JumpTest → ℝ) (hp : readsAt f P t) :
    let C := family hζ hm hf hF Y A hd
    let act := fun i (j : C.J i) => baseEquiv hF ((C.slice i).label j)
    let n := 2*(r*q)
    let V := entry hζ hm hf C (fun i => i.val) act Q r n w k t
    let U := exitRow hζ hm hf C (fun i => i.val) act Q r n w k t
    (∑ a, ∑ σ, P (V a σ)) - (∑ a, ∑ σ, P (U a σ)) =
      ∑ s : BandSlot Gal(E/F) X, bandMass s * bandEval f n s := by
  intro C act n V U
  rw [← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  rw [sum_comm,← (baseEquiv hF).sum_comp]
  refine (sum_congr rfl (fun g _ => read_orders d w k hw t ht hx f hf0 P hp g)).trans ?_
  simp only [Fintype.sum_prod_type,bandMass,n]

end
end Erdos137.Up
#print axioms Erdos137.Up.sum_orders
