import ScalarUniform
import GeomPartition

/- Projection of a single cluster to the band data of the arithmetic
frame. The orientation of the cyclotomic quotient and selection by the
quadratic base embedding are independent Boolean labels. -/
namespace Erdos137.Scalar.Sink
open Erdos137.Relative NumberField Finset Module
open scoped Classical
noncomputable section

structure Slice (G J U : Type) (X : ℕ) where
  label : J → G × Bool
  side : J → Bool
  D : (Bool × Cell X → ℕ) → U → ℕ
  mono : Monotone D
  zero : D 0 = 0

namespace Slice
variable {G J U K : Type} {X : ℕ} [Field K] (P : Slice G J U X)
  (A : J → Matrix (Fin 2) (Fin 2) K) (hd : ∀ j, (A j).det ≠ 0)

def slot (s : J × Cell X) : BandSlot G X :=
  ((P.label s.1).1,(P.label s.1).2,s.2)

def chart : Chart (J × Cell X) (Bool × Cell X) J U :=
  byAut P.side P.D P.mono P.zero

def setting : Setting K (J × Cell X) J where
  tag := Prod.fst
  A := A
  det := hd
  a s := if (P.label s.1).2 then cellOrder s.2.1.val s.2.2 else 0
  t s := s.2.1.val%9
  cap s := by split; exact cell_order_le (mem_Ico.mp s.2.1.property).1 s.2.2; exact Nat.zero_le _

def envelope : Envelope P.chart (P.setting A hd) where
  b c := cellOrder c.2.1.val c.2.2
  t c := c.2.1.val%9
  use j := (P.label j).2
  tag _ := rfl
  ha _ := rfl
  ht _ := rfl
  cap c := cell_order_le (mem_Ico.mp c.2.1.property).1 c.2.2

theorem cap (N Z : ℕ) (hZ : 32*N ≤ Z) (c : Bool × Cell X) :
    4*N*(P.envelope A hd).t c ≤ Z := by
  have hc : (P.envelope A hd).t c ≤ 8 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide : 0<9))
  exact (Nat.mul_le_mul_left (4*N) hc).trans ((show 4*N*8 = 32*N by ring).le.trans hZ)

theorem cast_orders (s : J × Cell X) :
    ((P.setting A hd).t s : ℝ) = bandTrace (P.slot s) ∧
    ((P.setting A hd).a s : ℝ) = bandOrder (P.slot s) := by
  refine ⟨rfl,?_⟩
  simp [setting,slot,bandOrder,cellA,apply_ite Nat.cast]
  rfl

theorem inactive (s : J × Cell X) (hs : (P.label s.1).2 = false) (n : ℕ) (L : ℝ) :
    let v := P.slot s
    bandMass v * (bandOrder v * L) = 0 ∧
    bandMass v * bandOrder v = 0 ∧
    (∑ i ∈ range (n+1), order n (bandTrace v) (bandOrder v) i) =
      (n+1:ℝ)*(n*bandTrace v) ∧
    (∑ i ∈ range (n+1), (order n (bandTrace v) (bandOrder v) i)^2) =
      (n+1:ℝ)*(n*bandTrace v)^2 ∧
    (∑ i ∈ range (n+1), order n (bandTrace v) (bandOrder v) i*gs n L i) =
      n*gram n*bandTrace v := by
  intro v
  have he : bandOrder v = 0 := by simp [v,slot,bandOrder,hs]
  refine ⟨by rw [he,zero_mul,mul_zero],by rw [he,mul_zero],?_⟩
  refine ⟨order_sum ..,?_,?_⟩
  · rw [he,order_sq]; ring
  · rw [he,gs_weighted,gram]; ring

section field
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois ℚ E] [IsGalois F E] [IsTotallyReal F]
  (Q : Slice Gal(E/F) J U X) (hF : Module.finrank ℚ F = 2)

theorem conjugate {φ : E →+* ℂ} {c : Gal(E/ℚ)} (hc : ComplexEmbedding.IsConj φ c)
    (s z : J × Cell X) (hg : bandLabel hF (Q.slot z) = c * bandLabel hF (Q.slot s))
    (hs : Q.side s.1 ≠ Q.side z.1) :
    Q.chart.touch s z ∧ (Q.label s.1).2 = (Q.label z.1).2 := by
  refine ⟨.inr hs,?_⟩
  change baseEquiv hF (Q.label z.1) = c * baseEquiv hF (Q.label s.1) at hg
  rw [baseEquiv_conj hF hc] at hg
  have h := congrArg Prod.snd ((baseEquiv hF).injective hg).symm
  exact h

omit [IsTotallyReal F] in
theorem profile (s : J × Cell X) {u : ℝ} (hu : 1 ≤ u) (h : inside s.2 u) :
    ((Q.setting A hd).t s : ℝ) = (Trace.carry u : ℝ) ∧
    ((Q.setting A hd).a s : ℝ) =
      if selected F (bandLabel hF (Q.slot s)) then Mixed.profile (1/u) else 0 := by
  rw [(Q.cast_orders A hd s).1,(Q.cast_orders A hd s).2]
  exact band_value hF (Q.slot s) hu h
end field

end Slice
end
end Erdos137.Scalar.Sink
