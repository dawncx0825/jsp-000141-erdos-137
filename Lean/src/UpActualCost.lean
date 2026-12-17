import UpPool
import UpNormalize

namespace Erdos137.Up
open OAI.NumberTheory.Beal Cone WindowPrice NumberField Finset Erdos137.Price
open Erdos137.Relative.Joint
open scoped Classical BigOperators
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
  {M X Z : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
  {I : Type} [Fintype I] (V U : I → Actual E) (fee : I → ℝ)
  (D : ∀ i, LeafData hζ t X Z (V i) (fee i))
  (A : Arrangement hζ V U fee D)
  {J : Type} [Fintype J] [Nonempty J] {κ ω₀ : ℝ} (hk : 0 < κ)
  {b : ℕ} (hb : 0 < b)
  {S : Type} [Finite S] [Nonempty S] {a : Env S}

abbrev MarkIndex (J I : Type) (X Z : ℕ) := J × I × Parts X Z

def cells (j : MarkIndex J I X Z) := (D j.2.1).V j.2.2
def factor (j : MarkIndex J I X Z) := portion j.2.2
theorem factor_pos (j : MarkIndex J I X Z) : 0 < factor j := portion_pos _

variable {ω : MarkIndex J I X Z → ℝ} (C : ∀ i, Current E a b (ω i))
  (H : ℝ) {Y : J → I → Parts X Z → ℝ}
  (hy : ∀ j i l, 0 ≤ Y j i l) (p : Padding) (rest : Test E a)

def nowRate (hk : 0 < κ) (Y : J → I → Parts X Z → ℝ) (x : MarkIndex J I X Z) :=
  leafToll A.m (cells hζ V fee D x) (factor_pos x) hk (Y x.1 x.2.1 x.2.2)

def nowPlan (hk : 0 < κ) (hb : 0 < b) (hy : ∀ j i l, 0 ≤ Y j i l) :=
  pool A.m (cells hζ V fee D) factor C H p rest factor_pos hk hb
    (Y:=fun x => Y x.1 x.2.1 x.2.2) (fun x => hy _ _ _)

omit [Nonempty S] in
theorem actual_payment (hw : 0 < ω₀) :
    let G := nowPlan hζ V U fee D A C H p rest hk hb hy
    let scale := (Fintype.card J:ℝ)*b*ω₀
    G.budget κ loose / scale =
      (𝔼 j, toll hζ V U fee D A hk (Y j)) +
      (κ*G.rest.fee + imbalance b ω₀ ω (nowRate hζ V U fee D A hk Y))/scale := by
  intro G scale
  have he : G.budget κ loose = κ*G.rest.fee +
      ∑ i, ω i*b*nowRate hζ V U fee D A hk Y i := by
    unfold G nowPlan
    rw [pool_cost]
    simp only [pool,catalog,map_add,map_sum,mul_add,mul_sum,nowRate]
  rw [he]
  exact normalize_payment (by exact_mod_cast hb : 0 < (b:ℝ)) hw ω
    (nowRate hζ V U fee D A hk Y) (κ*G.rest.fee)

theorem actual_admissible
    (hr : ∀ x, (C x).square ≤ (Y x.1 x.2.1 x.2.2)^2) :
    ∀ i, ((nowPlan hζ V U fee D A C H p rest hk hb hy).group i).Admissible :=
  pool_admissible A.m (cells hζ V fee D) factor factor_pos hk hb C H
    (Y:=fun x => Y x.1 x.2.1 x.2.2) (fun x => hy _ _ _) p rest hr

end
end Erdos137.Up
#print axioms Erdos137.Up.actual_payment
#print axioms Erdos137.Up.actual_admissible
