import GeomCascadePath

/- Asynchronous reading transport. Each column retains only its own
   occupied requests. The staggered first requests enter the running
   upper bound on their own level. Earlier terminal requests need no
   continuation in a dummy column. -/
noncomputable section
namespace Erdos137.Relative.Cascade.Async
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone ProbeCalculus Profile Filter Finset Sensor
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} {X : L.ι → Type}
  [∀ k, Finite (X k)] [∀ k, Nonempty (X k)]
  {A : ∀ k, Env (X k)} {I : Type} [Fintype I]

def previous (R : Read L.series A) (G : ℕ → Read L.series A) : ℕ → Read L.series A
  | 0 => R
  | a+1 => R ⊔ G a

def heads (start : I → ℕ) (Q : I → Read L.series A) (a : ℕ) :=
  (univ.filter fun i => start i < a).sup Q

theorem accumulate (R : Read L.series A) (start : I → ℕ) (Q : I → Read L.series A)
    (F G : ℕ → Read L.series A) (e : ℕ → Asymptotic L.U) (m : ℕ)
    (step : ∀ a, a < m → (F a).UB (G a) (e a))
    (first : ∀ i, Q i ≤ F (start i))
    (raise : ∀ a, a < m → G a ≤ R ⊔ G (a+1) ⊔ F (a+1)) :
    (heads start Q m).UB (previous R G m) (∑ a ∈ range m, e a) := by
  induction m with
  | zero =>
    rw [sum_range_zero,previous]
    exact (Read.ub_refl R).mono (by simp [heads]) le_rfl
  | succ m ih =>
    rw [sum_range_succ]
    have hq : heads start Q (m+1) ≤ heads start Q m ⊔ F m := by
      refine Finset.sup_le fun i hi => ?_
      have he := (mem_filter.mp hi).2
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ he) with h|h
      · exact le_sup_of_le_left (Finset.le_sup (f := Q) (mem_filter.mpr ⟨mem_univ i,h⟩))
      · exact le_sup_of_le_right ((first i).trans_eq (congrArg F h))
    have ht : previous R G m ⊔ F m ≤ previous R G (m+1) ⊔ F m := by
      refine sup_le ?_ le_sup_right
      cases m with
      | zero => exact le_sup_left.trans le_sup_left
      | succ k => exact sup_le (le_sup_left.trans le_sup_left) (raise k (by omega))
    have h₁ := (ih (fun i hi => step i (by omega))
      (fun i hi => raise i (by omega))).sup_right (F m)
    have h₂ := (step m (by omega)).sup_left (previous R G (m+1))
    have hg : G m ≤ previous R G (m+1) := le_sup_right
    exact (h₁.mono hq ht).trans (h₂.mono le_rfl (sup_le le_rfl hg))

variable {n m : ℕ} {a u B : ℝ} (start : I → ℕ)

def time (p : I × Fin (n+1)) := start p.1 + p.2.val
def active (n q : ℕ) := univ.filter fun p : I × Fin (n+1) => time start p = q

def atTime (c : Cut) (a : ℝ) (F : I → ℕ → ℝ → ℝ) (x : I → ℕ → signal L X)
    (n q : ℕ) : Read L.series A :=
  (active start n q).sup fun p => (L.view c .id a (F p.1 p.2.val)).read (x p.1 p.2.val)

theorem member (c : Cut) (a : ℝ) (F : I → ℕ → ℝ → ℝ)
    (x : I → ℕ → signal L X) {q : ℕ} {p : I × Fin (n+1)} (hp : p ∈ active start n q) :
    (L.view c .id a (F p.1 p.2.val)).read (x p.1 p.2.val) ≤
      atTime (A := A) start c a F x n q := by
  unfold atTime
  exact Finset.le_sup (f := fun t : I × Fin (n+1) =>
    ((L.view c .id a (F t.1 t.2.val)).read (x t.1 t.2.val) : Read L.series A)) hp

set_option maxHeartbeats 850000 in
theorem transport [L.WindowLaws] [Bose] (R : Read L.series A) (c : Cut)
    (z : I → Column (n+1) a u B) (x : I → ℕ → signal L X)
    (hx : ∀ j, j ≤ n → typed A c (fun i => x i j))
    (last : ∀ i, start i + n ≤ m)
    (step : ∀ q ≤ m, atTime start c a (fun i => (z i).G) x n q ≤
      R ⊔ atTime start c a (fun i => (z i).G) x n (q+1) ⊔
       atTime start c a (fun i => (z i).F) x n (q+1))
    (tail : atTime start c a (fun i => (z i).G) x n m ≤ R)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hb : 0 ≤ B) :
    (layer A c a (fun i => (z i).F 0) (fun i => x i 0)).UB R
      (∑ i, (toll L c.J (z i).base + Asymptotic.const L.U
        (4*((n+1 : ℕ):ℝ)*B*u - c.J.mass *
          (∑ j ∈ range (n+1), (z i).δ j / (z i).l j)))) := by
  let F := atTime (A := A) start c a (fun i => (z i).F) x n
  let G := atTime (A := A) start c a (fun i => (z i).G) x n
  let Q (i : I) : Read L.series A := (L.view c .id a ((z i).F 0)).read (x i 0)
  let fee (p : I × Fin (n+1)) :=
    (L.view c .id a ((z p.1).F p.2.val)).defect (L.view c .id a ((z p.1).G p.2.val))
  let e (q : ℕ) := ∑ p ∈ active start n q, fee p
  have h₁ (q) (_ : q < m+1) : (F q).UB (G q) (e q) :=
    Read.ub_finset_sup fun p _ => Probe.read_ub (hx _ (Nat.le_of_lt_succ p.2.isLt) p.1) _ _
  have h₂ (i : I) : Q i ≤ F (start i) := by
    have he : (i,⟨0,Nat.succ_pos n⟩) ∈ active start n (start i) :=
      mem_filter.mpr ⟨mem_univ _, rfl⟩
    have hq := member (A := A) start c a (fun t => (z t).F) x he
    exact hq
  have h := accumulate R start Q F G e (m+1) h₁ h₂ (fun q h => step q (Nat.le_of_lt_succ h))
  have he : (∑ q ∈ range (m+1), e q) = ∑ p, fee p := by
    refine sum_fiberwise_of_maps_to (g := time start) ?_ fee
    intro p _
    rw [mem_range,time]
    have := last p.1
    omega
  rw [he,Fintype.sum_prod_type] at h
  have hh : (layer A c a (fun i => (z i).F 0) (fun i => x i 0)) ≤ heads start Q (m+1) := by
    refine Finset.sup_le fun i _ => Finset.le_sup (f := Q) (mem_filter.mpr ⟨mem_univ i,?_⟩)
    have := last i
    omega
  refine (h.mono hh (sup_le le_rfl tail)).weaken (sum_le_sum fun i _ => ?_)
  rw [add_comm (toll L c.J (z i).base),← sub_le_iff_le_add]
  have hh' := toll_defect L c (z i).radial_F
    (z i).available (z i).radial_base (z i).positive
    hu hb ((z i).bound hu hu' hb)
  rw [← Fin.sum_univ_eq_sum_range] at hh'
  exact hh'

end Erdos137.Relative.Cascade.Async
#print axioms Erdos137.Relative.Cascade.Async.transport
