import GeomGram
import GeomRealize

namespace Erdos137.Relative
open Erdos137.Scalar NumberField Real Matrix Finset Filter Topology
open scoped Classical ComplexOrder
noncomputable section

/-- A finite linear combination of prefix-log determinants. This
includes differences for quotient volumes and successive row lengths. -/
structure PrefixSum (V M : Type) where
  count : ℕ
  point : Fin count → V
  coeff : Fin count → ℝ
  len : Fin count → ℕ
  row : ∀ j : Fin count, Matrix (Fin (len j)) M ℂ

variable {V M : Type} [Fintype M] [DecidableEq M]

namespace PrefixSum

def degree (s : PrefixSum V M) :=
  ∑ i, s.coeff i * (s.len i:ℝ)

def eval (s : PrefixSum V M) (Q : V → Matrix M M ℂ) :=
  ∑ i, s.coeff i * prefixLog (s.row i) (Q (s.point i))

def Good (s : PrefixSum V M) (Q : V → Matrix M M ℂ) :=
  ∀ i, (s.row i * (Q (s.point i))⁻¹ * (s.row i)ᴴ).det ≠ 0

theorem eval_limit (s : PrefixSum V M) {Q : V → Matrix M M ℂ}
    (hQ : ∀ v, (Q v).det ≠ 0) (hs : s.Good Q)
    {A : ℕ → V → Matrix M M ℂ}
    (h : ∀ v i j, Tendsto (fun k => A k v i j) atTop (𝓝 (Q v i j))) :
    Tendsto (fun k : ℕ => s.eval (fun v => ((k:ℂ)^2) • A k v) + s.degree * log (k:ℝ))
      atTop (𝓝 (s.eval Q)) := by
  unfold eval degree
  simp_rw [sum_mul,← sum_add_distrib,mul_assoc,← mul_add]
  apply tendsto_finsetSum
  intro i _
  have hh := (prefix_limit (s.row i) (A:=fun k => A k (s.point i))
    (hQ _) (hs i) (h (s.point i))).const_mul (s.coeff i)
  rw [Fintype.card_fin] at hh
  exact hh

end PrefixSum

variable {I J E : Type} [Field E]

structure GraphMetric (E M J : Type) [Field E] where
  main : PrefixSum (InfinitePlace E) M
  scalar : J → PrefixSum (InfinitePlace E) M
  flags : PrefixSum (InfinitePlace E) M

namespace GraphMetric

def Fits (g : GraphMetric E M J) (Q : InfinitePlace E → Matrix M M ℂ) (m : ℕ)
    (e C : ℝ) : Prop :=
  g.main.Good Q ∧ g.main.degree = (m:ℝ)+1 ∧ g.main.eval Q = gram m ∧
  (∀ j, (g.scalar j).Good Q ∧ (g.scalar j).degree = 1 ∧ (g.scalar j).eval Q = 0) ∧
  g.flags.Good Q ∧ g.flags.degree = 0 ∧ g.flags.eval Q = e*(index m*C)

def scale (g : GraphMetric E M J) (Q : InfinitePlace E → Matrix M M ℂ)
    (a : I → ℕ) (k : ℕ) : GraphScale I J where
  H := log k
  G := g.main.eval Q
  scalarG j := (g.scalar j).eval Q
  flags := g.flags.eval Q
  coeff i := log (a i)

theorem scale_limit (g : GraphMetric E M J) {Q : InfinitePlace E → Matrix M M ℂ}
    (hQ : ∀ v, (Q v).det ≠ 0)
    {m : ℕ} {e C Λ : ℝ} (hg : g.Fits Q m e C) (p : I → Profile)
    {A : ℕ → InfinitePlace E → Matrix M M ℂ} {a : ℕ → I → ℕ}
    (h : ∀ v i j, Tendsto (fun k => A k v i j) atTop (𝓝 (Q v i j)))
    (ha : ∀ i, Tendsto (fun k => log (a k i:ℝ)-log (k:ℝ)) atTop
      (𝓝 ((p i).B/e-log Λ))) :
    GraphLimit m e Λ C p
      (fun k : ℕ => g.scale (fun v => ((k:ℂ)^2) • A k v) (a k) k) := by
  obtain ⟨h₁,h₂,h₃,hs,h₄,h₅,h₆⟩ := hg
  refine ⟨?_,?_,?_,ha⟩
  · have q := g.main.eval_limit hQ h₁ h
    rw [h₂,h₃] at q
    exact q
  · intro j
    obtain ⟨u,v,w⟩ := hs j
    have q := (g.scalar j).eval_limit hQ u h
    simp only [v,w,one_mul] at q
    exact q
  · have q := g.flags.eval_limit hQ h₄ h
    simp only [h₅,h₆,zero_mul,add_zero] at q
    exact q

end GraphMetric
end
end Erdos137.Relative
#print axioms Erdos137.Relative.GraphMetric.scale_limit
