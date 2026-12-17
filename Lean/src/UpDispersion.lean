import UpAllocate
import UpSheet

namespace Erdos137.Up
open Erdos137.Relative Erdos137.Shift Erdos137.Shift.Band Erdos137.Price Finset NumberField
open Erdos137.Scalar Erdos137.Scalar.Sink
open scoped Classical
noncomputable section

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  {X M Z : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M)
  {t : ℝ} (ht : 1 ≤ t)

theorem indicator_Q (V : Actual E) (ht : 1 ≤ t)
    (hb : ∀ σ u, 0 < u → (V σ).eval u = 0 ∨ (V σ).eval u = 1) :
    (packet hζ 1 t V).Q = (packet hζ 1 t V).R := by
  refine sum_congr rfl fun σ _ => intervalIntegral.integral_congr ?_
  rw [Set.uIcc_of_le ht]
  intro u hu
  simp only [Nat.cast_one,div_one]
  rcases hb σ u (zero_lt_one.trans_le hu.1) with h|h <;> simp [h]

variable {I : Type} [Fintype I]
include ht in
theorem rank_total (V : I → Actual E) (W : Actual E)
    (hv : ∀ σ u, ∑ i, (V i σ).eval u = (W σ).eval u) :
    (∑ i, (packet hζ 1 t (V i)).R) = (packet hζ 1 t W).R := by
  simp only [packet,galRank,Pair.second]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [← intervalIntegral.integral_finsetSum (fun i _ => (Pair.eval_second (V i σ) one_pos ht).int)]
  exact intervalIntegral.integral_congr fun u _ => by rw [← sum_div,hv]

def marker (e D c W old : ℝ) (p : Profile) :=
  c⁻¹ * (p.R*(c*W + (old+p.B)/e + D/2) + p.A)

theorem marker_value (e D c W old : ℝ) (p : Profile) (hc : c ≠ 0) (hq : p.Q = p.R) :
    marker e D c W old p = W*p.R + c⁻¹*p.energy e D +
      c⁻¹*(p.C+p.R*old/e) := by
  unfold marker Profile.energy
  rw [hq]
  rw [show p.R*(c*W + (old+p.B)/e + D/2) + p.A = c*(W*p.R) +
    (p.A + D/2*p.R + p.B*p.R/e - p.C) + (p.C+p.R*old/e) by ring]
  rw [mul_add,mul_add,inv_mul_cancel_left₀ hc]

variable (hm : M.Prime) (h : (ZMod M)ˣ) {J : Type} [Fintype J] (act : J → Gal(E/ℚ))
  (p : Label J X) (hp : Valid Z p)

theorem portion_pos (i : Parts X Z) : 0 < portion i := by
  cases i <;> simp only [portion,smallLeaves] <;> positivity

include ht in
theorem marked_sum (hi : Function.Injective act) (W : ℝ) (old : Parts X Z → ℝ) :
    let V := allocate hζ hm h act p hp
    let e := (Fintype.card Gal(E/ℚ):ℝ)
    let D := differentSum hζ
    let P := fun i => packet hζ 1 t (V i)
    (∑ i, marker e D (portion i) W (old i) (P i)) =
      W*(packet hζ 1 t (galRow hζ hm h act Z p)).R +
      reward hζ hm h act t Z (smallLeaves (Bool × Cell X) Z) p +
      ∑ i, (portion i)⁻¹*((P i).C+(P i).R*old i/e) := by
  intro V e D P
  have he (i : Parts X Z) := marker_value e D (portion i) W (old i) (P i)
    (portion_pos i).ne' (indicator_Q hζ (V i) ht (fun σ _ => allocate_binary hζ hm h act p hp hi i σ))
  simp_rw [he]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← allocate_fee hζ hm h act ht p hp,
    ← rank_total hζ ht V _ (allocate_value hζ hm h act p hp)]
  rfl

end
end Erdos137.Up
#print axioms Erdos137.Up.marked_sum


namespace Erdos137.Up
open Erdos137.Relative Erdos137.Shift Erdos137.Shift.Band Erdos137.Price Finset NumberField
open Erdos137.Scalar Erdos137.Scalar.Sink
open scoped Classical
noncomputable section
variable {I G L : Type} [Field L] [Fintype I] {X M Z : ℕ}
  {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  [NeZero M]
  {ζ : E} (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (hf : (X:ℝ) < M-1)
  (C : Family G L I X) (h : I → (ZMod M)ˣ)
  (act : ∀ i, C.J i → Gal(E/ℚ)) {Y : ℝ}
  (Q : ∀ i, Lines (C.J i) (orbit hm hf (h i)) Y Z)
  (r n w k : ℕ) (t : ℝ)


structure LeafData (X Z : ℕ) (W : Actual E) (cost : ℝ) where
  V : Parts X Z → Actual E
  bit : ∀ i σ u, 0 < u → (V i σ).eval u = 0 ∨ (V i σ).eval u = 1
  exactSum : ∀ σ u, ∑ i, (V i σ).eval u = (W σ).eval u
  total : ∀ (D : ℝ) (old : Parts X Z → ℝ),
    let P := fun i => packet hζ 1 t (V i)
    let e := (Fintype.card Gal(E/ℚ):ℝ)
    (∑ i, marker e (differentSum hζ) (portion i) D (old i) (P i)) =
      D*(packet hζ 1 t W).R + cost + ∑ i, (portion i)⁻¹*((P i).C+(P i).R*old i/e)

theorem leaf_data (hi : ∀ i, Function.Injective (act i)) (ht : 1 ≤ t)
    (a : Roster C r n k) :
    Nonempty (LeafData hζ t X Z (entry hζ hm hf C h act Q r n w k t a)
      (share hζ hm hf C h act Q r n w k t (smallLeaves (Bool × Cell X) Z) a)) := by
  let B := reset (Q a.1) t
  let T := B.T a.2.1
  let D := B.D a.2.1
  let p := startTag T D w k a.2.2
  have hp : Valid T.Z p := incoming_valid T D w k
    ((B.hd a.2.1).trans (B.ht a.2.1).symm) _ (List.get_mem _ _)
  have hb : T.Z = Z := B.ht _
  change Nonempty (LeafData hζ t X Z (galRow hζ hm (h a.1) (act a.1) T.Z p)
    (reward hζ hm (h a.1) (act a.1) t T.Z (smallLeaves (Bool × Cell X) Z) p))
  rw [hb] at hp ⊢
  exact ⟨{
    V := allocate hζ hm (h a.1) (act a.1) p hp
    bit := fun i σ _ => allocate_binary hζ hm (h a.1) (act a.1) p hp (hi a.1) i σ
    exactSum := allocate_value hζ hm (h a.1) (act a.1) p hp
    total := marked_sum hζ ht hm (h a.1) (act a.1) p hp (hi a.1) }⟩

end
end Erdos137.Up
#print axioms Erdos137.Up.leaf_data
