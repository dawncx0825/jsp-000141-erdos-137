import GeomNominal

/- The columns of the single-window protocol are retained literally:
   the index remembers the batch, the signal, and the labelled band.
   The other windows can be any common exact presentation. -/
noncomputable section
namespace Erdos137.Relative
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus WindowPrice.Mux Finset Joint NumberField
open scoped Classical BigOperators

variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  [Finite X] [Nonempty X] [Fintype D]

namespace Multiplex

def attach {I : Type} (P : Mux E A Unit D 1)
    (w : I → Win E A) (b : I → Band) (h : I → ℝ) :=
  solo (P.tap ()) (Sum.elim P.win w) (Sum.elim P.base b)
    (Sum.elim (fun i => P.top i 0) h)

theorem attach_exact {I : Type} [Fintype I] {P : Mux E A Unit D 1} {t : Test E A}
    (he : Exact P t) (w : I → Win E A) (b : I → Band) (h : I → ℝ) :
    Exact (attach P w b h) (t + ∑ i, Test.win (w i) (b i) (h i)) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro p hp
    rw [Test.all_add,Test.all_sum] at hp
    rintro (i|i)
    · exact he.win p hp.1 i
    · exact (Test.all_win ..).mp (hp.2 i (mem_univ _))
  · rw [Fintype.sum_sum_type,map_add,map_sum,← he.fee]
    simp [attach,solo]
  · intro v κ L g d
    have e : (attach P w b h).windows g d = P.windows g d +
        (∑ i, Test.win (w i) (b i) (g * (h i - d * ((w i).tau/(b i).hi)))) := by
      rw [windows,Fintype.sum_sum_type]; rfl
    rw [map_add,map_add,Test.read_add,he.read,e,Test.read_add,← sup_assoc]
    simp [map_sum,attach,solo]
  · intro f
    rw [Fintype.sum_sum_type,map_add,map_sum,← he.weights]
    simp [attach,solo]

end Multiplex

namespace Joint.Plan
variable (G : Plan E A)

abbrev Col := Σ j : Fin G.count, Fin (G.group j).d × Fin (G.group j).J.N

def win (c : G.Col) : Win E A :=
  let B := G.group c.1
  Win.marker (B.I c.2.1) _ ((B.typed c.2.1).post (Joint.act (B.J.label c.2.2)))

def band (c : G.Col) := (G.group c.1).J.band c.2.2
def top (c : G.Col) := (G.group c.1).top c.2.1 c.2.2

omit [Finite X] [Nonempty X] in
theorem unpack :
    G.test = G.rest + ∑ c, Test.win (G.win c) (G.band c) (G.top c) := by
  rw [Fintype.sum_sigma]
  simp_rw [Fintype.sum_prod_type]
  rfl

def mux (P : Mux E A Unit D 1) := Multiplex.attach P G.win G.band G.top

theorem mux_exact {P : Mux E A Unit D 1} {Y : Joint.Rows E A} {κ : ℝ} {hk : 0 < κ}
    (h : Multiplex.Exact P (G.rest + Y.test hk)) :
    Multiplex.Exact (G.mux P) (G.test + Y.test hk) := by
  rw [G.unpack,add_right_comm]
  exact Multiplex.attach_exact h G.win G.band G.top

theorem layout {Y : Joint.Rows E A} {κ : ℝ} {hk : 0 < κ}
    (h : (G.rest + Y.test hk).Literal) :
    ∃ (D : Type) (_ : Fintype D) (P : Mux E A Unit D 1),
      Multiplex.Exact (G.mux P) (G.test + Y.test hk) := by
  obtain ⟨D,_,P,hP⟩ := Multiplex.literal _ h
  exact ⟨D,inferInstance,P,G.mux_exact hP⟩

end Joint.Plan
end Erdos137.Relative
#print axioms Erdos137.Relative.Joint.Plan.layout
