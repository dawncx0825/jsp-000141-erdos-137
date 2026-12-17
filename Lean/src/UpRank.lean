import UpSlots

namespace Erdos137.Up
open Erdos137.Relative Erdos137.Shift Erdos137.Shift.Band Erdos137.Scalar.Sink
open Finset NumberField MeasureTheory
open scoped Classical
noncomputable section
variable {X M Z : ℕ} {L S : Type}

def ceiling (X : ℕ) := 3 + 2*Fintype.card (Bool × Cell X)

theorem decode_le (R : Rule X M L) (Y : ℝ) (g : S → Bool × Cell X)
    (p : Tag (Bool × Cell X) S) (hp : Valid Z p) (x : S ⊕ L × ℝ) :
    decode g (R.extend Y) Z p x ≤ ceiling X * Z := by
  unfold ceiling
  rcases x with s|⟨j,u⟩
  · change p.1 (g s) + Z * p.2 s ≤ _
    have h1 := hp.1 (g s)
    have h2 := Nat.mul_le_mul_left Z (hp.2 s)
    rw [add_mul]
    omega
  change R.extend Y p.1 (j,u) ≤ _
  unfold Rule.extend Rule.value
  split
  · refine (sum_le_sum (g:=fun _ => 2*Z) (fun i _ => ?_)).trans ?_
    · simpa using Nat.mul_le_mul (hp.1 i) (R.bit_one i j u)
    rw [sum_const,card_univ,smul_eq_mul,add_mul,mul_comm 2 (Fintype.card _),mul_assoc]
    exact Nat.le_add_left _ _
  exact Nat.zero_le _

variable {E : Type} [Field E] [NumberField E] [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime) (hf : (X:ℝ) < M-1)
  (h : (ZMod M)ˣ) {J : Type} [Fintype J] (act : J → Gal(E/ℚ)) (side : J → Bool)

def galRow (Z : ℕ) (p : Tag (Bool × Cell X) (J × Cell X)) (σ : Gal(E/ℚ)) : JumpTest :=
  (Price.lift hζ (extensionTest hm h p.1) σ).plus
    (JumpTest.sum univ (fun s => JumpTest.scale ((Z:ℝ)*p.2 s) (galSingle act s σ)))

theorem galRow_eval (Z : ℕ) (p : Tag (Bool × Cell X) (J × Cell X)) (σ : Gal(E/ℚ)) (u : ℝ) :
    (galRow hζ hm h act Z p σ).eval u = rowValue hζ hm h act Z p σ u := by
  simp only [galRow,rowValue,JumpTest.plus_eval,JumpTest.sum_eval,JumpTest.scale_eval]

theorem row_le (hi : Function.Injective act)
    (ho : ∀ j, (orbit hm hf h).side (side j) = hζ.autToPow ℚ (act j))
    (p : Tag (Bool × Cell X) (J × Cell X)) (hp : Valid Z p)
    (σ : Gal(E/ℚ)) {u : ℝ} (hu : 0 < u) :
    (galRow hζ hm h act Z p σ).eval u ≤ (ceiling X:ℝ)*Z := by
  have hy : (X:ℝ) ≤ max (X:ℝ) u + 1 := by linarith [le_max_left (X:ℝ) u]
  have ht : u < max (X:ℝ) u + 1 := by linarith [le_max_right (X:ℝ) u]
  rw [galRow_eval,row_decode hζ hm hf h act side hi ho hy Z p σ hu ht,← Nat.cast_mul]
  exact Nat.cast_le.mpr (decode_le _ _ _ _ hp _)

end
end Erdos137.Up
#print axioms Erdos137.Up.decode_le
#print axioms Erdos137.Up.row_le
