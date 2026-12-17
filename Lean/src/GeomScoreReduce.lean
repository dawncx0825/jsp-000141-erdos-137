import GeomScoreVal

/- Reduce an entire edge coefficient term by term. When D has
   negative score it is never reduced as a separate element. -/
noncomputable section
namespace Erdos137.Relative.Cascade.Chart
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Gauss NumberField Filter Real MvPolynomial Finset
open scoped Topology Classical
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    {L : ScaledModel v κ} {α : Type} {w : α → ℝ} {s : ℝ} (T : Chart L w)

theorem red_sum (j : L.ι) {I : Type} (f : I → L.B) (d : Finset I)
    (h : ∀ i ∈ d, f i ∈ (L.lab j.1).S j.2) :
    L.red j (∑ i ∈ d, f i) = ∑ i ∈ d, L.red j (f i) := by
  induction d using Finset.induction_on with
  | empty => simp [ScaledModel.red]
  | @insert i d hi ih =>
    have hs : ∀ x ∈ d, f x ∈ (L.lab j.1).S j.2 :=
      fun x hx => h _ (mem_insert_of_mem hx)
    rw [sum_insert hi, sum_insert hi, ScaledModel.red,
      (L.lab j.1).red_add (h _ (mem_insert_self ..)) (sum_mem hs)]
    exact congrArg (_ + ·) (ih hs)

def coeff (P : MvPolynomial α K) (j : L.ι) : L.R j :=
  ∑ d : P.support, T.reduced d.val (P.coeff d.val) j

theorem reduce {P : MvPolynomial α K} (h : High w s P) (hs : 0 < s)
    (ha : ∀ d ∈ P.support, v.abv (P.coeff d) ≤ 1) :
    ∀ᶠ j in L.U,
      eval₂Hom L.emb (T.x j.1) P ∈ (L.lab j.1).S j.2 ∧
      L.red j (eval₂Hom L.emb (T.x j.1) P) = T.coeff P j := by
  have ho : ∀ᶠ i in L.u, ∀ d : P.support, T.monomial d.val (P.coeff d.val) i ∈ (L.lab i).O :=
    eventually_all.mpr fun d => T.integral _ _ (hs.trans_le (h d.val d.property)) (ha _ d.property)
  rw [L.eventually_iff]
  filter_upwards [ho] with i hi
  have he : ∀ᶠ k in LocalModel.U L.B, ∀ d : P.support,
      T.monomial d.val (P.coeff d.val) i ∈ (L.lab i).S k :=
    eventually_all.mpr fun d => (L.lab i).eventually_mem_S (hi d)
  filter_upwards [he] with k hk
  rw [expand (P := P) (D := P.support) Subset.rfl]
  exact ⟨sum_mem fun d _ => hk d,
    red_sum (L := L) (i,k) (fun d : P.support => T.monomial d.val (P.coeff d.val) i)
      univ (fun d _ => hk d)⟩

end Erdos137.Relative.Cascade.Chart
#print axioms Erdos137.Relative.Cascade.Chart.reduce
