import PriceLayerMatrix

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
  (T : Frame L P b) (I : Sector) {s : Jets.Slot p K} {j : ℕ} {g : Strip b} {D : Band}
  {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]

variable {α : Type} [Fintype α] [DecidableEq α]

theorem layer_rows (A : BProbe L I Y) (hs : s.1 ≤ b.shifts) (hj : 2*(j+1) ≤ b.n)
    (hg : g.On D) (r : α → ∀ i, Y i →+ T.X i)
    (M : Matrix α α P.R) (hm : P.ev s M.det ≠ 0)
    (hr : ∀ k, (T.jet I s j g).pull (r k) ≤ A)
    (hw : ∀ k, (T.jet I s (j+1) g).pull (word T r (M k)) ≤ A) :
    (univ.sup fun k => (T.jet I s (j+1) g).pull (r k)).defect A ≤
      D.width * (Scalar.price (P.ev s M.det) / (p.val:ℝ)^s.1) := by
  let e := (Fintype.equivFin α).symm
  let N := M.submatrix e e
  have hN : detEval P s N = P.ev s M.det := by rw [detEval,Matrix.det_submatrix_equiv_self]
  let R (i) := r (e i)
  have hW (i) : word T R (N i) = word T r (M (e i)) :=
    e.sum_comp fun a => term T (M (e i) a) (r a)
  have h := layer_matrix T I A hs hj hg R N (ne_of_eq_of_ne hN hm) (fun k => hr (e k))
    (fun k => (hW k).symm ▸ hw (e k))
  rw [hN] at h
  refine (defect_mono ?_ le_rfl).trans h
  refine Finset.sup_le fun a _ => ?_
  exact Finset.le_sup_of_le (mem_univ (e.symm a)) (by simp [R])

variable {β : Type} [Finite β]

def mixO (r : α → Form (b.alphabet K) β) (c : α → 𝓞 K) : Form (b.alphabet K) β :=
  ∑ i, modO (p.val ^ b.n) (c i) • r i

theorem word_of (r : α → Form (b.alphabet K) β) (c : α → 𝓞 K)
    (Q : BProbe L I T.X) :
    Q.pull (word T (fun i => literalRow T (r i).toAddMonoidHom) (fun i => P.of (c i))) =
    Q.pull (literalRow T (mixO r c).toAddMonoidHom) := by
  refine pull_congr Q ?_
  filter_upwards [eventually_all.mpr (fun i => T.compatible (c i))] with a ha t
  simp only [word,term,Finset.sum_apply,AddMonoidHom.finsetSum_apply,
    AddMonoidHom.comp_apply,Coeff.act_apply,ha]
  change (∑ i, T.literal a (modO _ (c i)) * T.literal a (r i t)) =
    T.literal a (mixO r c t)
  simp only [mixO,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,map_sum,map_mul]

theorem layer_literal (A : BProbe L I (fun _ => β → b.alphabet K))
    (hs : s.1 ≤ b.shifts) (hj : 2*(j+1) ≤ b.n) (hg : g.On D)
    (r : α → Form (b.alphabet K) β) (M : Matrix α α (𝓞 K)) (hm : (M.det:K) ≠ 0)
    (hr : ∀ k, (T.jet I s j g).pull (literalRow T (r k).toAddMonoidHom) ≤ A)
    (hw : ∀ k, (T.jet I s (j+1) g).pull (literalRow T (mixO r (M k)).toAddMonoidHom) ≤ A) :
    (univ.sup fun k => (T.jet I s (j+1) g).pull (literalRow T (r k).toAddMonoidHom)).defect A ≤
      D.width * (Scalar.price (s.2 (M.det:K)) / (p.val:ℝ)^s.1) := by
  let N := P.of.mapMatrix M
  have he : P.ev s N.det = s.2 (M.det:K) := by
    unfold N
    rw [← RingHom.map_det,P.ev_of]
  rw [← he]
  exact layer_rows T I A hs hj hg (fun i => literalRow T (r i).toAddMonoidHom)
    N (ne_of_eq_of_ne he ((map_ne_zero s.2).mpr hm)) hr
    (fun k => (word_of T I r (M k) _).trans_le (hw k))

end
end Erdos137.Price
#print axioms Erdos137.Price.layer_literal
