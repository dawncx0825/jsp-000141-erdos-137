import UpFinalPlanSetup
import UpFinalPlanAffine
import UpFinalPlanPi
import UpFinalFillMenu
import UpFinalOpenVar
import UpChebRealPeriod
import UpChebRealCycle
import UpChebRealOrbit
import UpJetMarkPlan
import UpJetMarkGrid
import UpJetMarkPass
import UpJetMarkCount
import UpJetMarkWindows

/-!
# Concrete Per-`(y, g)` Grid Allocation, Lexicographic Filler Indexing, and Joint Pass Assembly

This module constructs:
1. Lexicographic sigma bijection `sigmaFinEquiv` preserving strict lexicographic order.
2. The 4-piece index map `symOf` separating active `J_sym` graph coordinates from
   Piece 1b, Piece 2, Piece 3 (`A₂`), and Piece 4 (`Fin.natAdd r₂`, blank).
3. Per-`(y, g) : Parts X Z × Gal(E/ℚ)` pattern families `symActive`, `symPatterns`, `symVol`,
   the exact identity `marked_credit_update_eq_sum_symVol`, and `allocate_yg`.
4. Lexicographic filler bijection `eFiller` (ordered with group `grp : Fin (k_sym + 1)` first),
   exact total filler length identity `sum_fillerWidth_eq`, and eventual `fillerCount ≤ G`.
-/

namespace Erdos137.FinalPlan

open NumberField Module Filter Finset Real
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone Jets Profile
open Erdos137.Up Erdos137.Up.Calendar Erdos137.PrimeSplit Erdos137.PrimeSplit.Placement
open Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
open Erdos137.Scalar.Frame.Cold.Prior Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Calibration Erdos137.Calibration.Edge Erdos137.Calibration.Edge.Joint
open Erdos137.FinalOpen Erdos137.Price Erdos137.Price.D5 Erdos137.Relative
open scoped Classical BigOperators Topology

noncomputable section
set_option autoImplicit false

/-! ## Section 1: Lexicographic `sigmaFinEquiv` -/

section SigmaFin

private def finCastEquiv {a b : ℕ} (h : a = b) : Fin a ≃ Fin b where
  toFun := Fin.cast h
  invFun := Fin.cast h.symm
  left_inv _ := rfl
  right_inv _ := rfl

private def sigmaSplit {m : ℕ} (n : Fin (m + 1) → ℕ) :
    (Σ i : Fin (m + 1), Fin (n i)) ≃
      (Σ i : Fin m, Fin (n i.castSucc)) ⊕ Fin (n (Fin.last m)) where
  toFun p :=
    if h : p.1.val < m then Sum.inl ⟨⟨p.1.val, h⟩, p.2⟩
    else
      have hlast : p.1 = Fin.last m := Fin.ext (by
        have hlt := p.1.isLt
        rw [Fin.val_last]
        omega)
      Sum.inr (Fin.cast (congrArg n hlast) p.2)
  invFun := Sum.elim (fun q => ⟨q.1.castSucc, q.2⟩) (fun j => ⟨Fin.last m, j⟩)
  left_inv p := by
    rcases p with ⟨⟨iv, hiv⟩, j⟩
    dsimp only
    split_ifs with h
    · rfl
    · have him : iv = m := by omega
      subst him
      rfl
  right_inv x := by
    rcases x with ⟨⟨k, hk⟩, j⟩ | j
    · dsimp only
      split_ifs with h
      · rfl
      · exfalso; exact h hk
    · dsimp only
      split_ifs with h
      · exfalso; simp at h
      · rfl

private theorem sigmaSplit_lt {m : ℕ} (n : Fin (m + 1) → ℕ)
    (i : Fin (m + 1)) (j : Fin (n i)) (h : i.val < m) :
    sigmaSplit n ⟨i, j⟩ = Sum.inl ⟨⟨i.val, h⟩, j⟩ := by
  dsimp only [sigmaSplit, Equiv.coe_fn_mk]
  split_ifs
  rfl

private theorem sigmaSplit_last {m : ℕ} (n : Fin (m + 1) → ℕ) (j : Fin (n (Fin.last m))) :
    sigmaSplit n ⟨Fin.last m, j⟩ = Sum.inr j := by
  dsimp only [sigmaSplit, Equiv.coe_fn_mk]
  split_ifs with h
  · exfalso; simp at h
  · rfl

/-- Lexicographic equivalence `(Σ i : Fin M, Fin (n i)) ≃ Fin (∑ i : Fin M, n i)`. -/
def sigmaFinEquiv {M : ℕ} (n : Fin M → ℕ) :
    (Σ i : Fin M, Fin (n i)) ≃ Fin (∑ i : Fin M, n i) :=
  match M with
  | 0 =>
    { toFun := fun x => Fin.elim0 x.1
      invFun := fun x => Fin.elim0 x
      left_inv := fun x => Fin.elim0 x.1
      right_inv := fun x => Fin.elim0 x }
  | m + 1 =>
    ((sigmaSplit n).trans ((sigmaFinEquiv (n ∘ (@Fin.castSucc m))).sumCongr (Equiv.refl _))).trans
      (finSumFinEquiv.trans (finCastEquiv (Fin.sum_univ_castSucc n).symm))

theorem sigmaFinEquiv_lt_of_fst_lt {M : ℕ} (n : Fin M → ℕ)
    {a b : Σ i : Fin M, Fin (n i)} (h : a.1 < b.1) :
    (sigmaFinEquiv n a).val < (sigmaFinEquiv n b).val := by
  induction M with
  | zero => exact Fin.elim0 a.1
  | succ m ih =>
    rcases a with ⟨ai, aj⟩
    rcases b with ⟨bi, bj⟩
    dsimp only at h
    have ha : ai.val < m := lt_of_lt_of_le h (Nat.le_of_lt_succ bi.isLt)
    dsimp only [sigmaFinEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, finCastEquiv,
      Fin.val_cast, Equiv.coe_fn_mk]
    rw [sigmaSplit_lt n ai aj ha]
    by_cases hb : bi.val < m
    · rw [sigmaSplit_lt n bi bj hb]
      change (sigmaFinEquiv (n ∘ Fin.castSucc) ⟨⟨ai.val, ha⟩, aj⟩).val <
        (sigmaFinEquiv (n ∘ Fin.castSucc) ⟨⟨bi.val, hb⟩, bj⟩).val
      exact ih (n ∘ Fin.castSucc) (show (⟨ai.val, ha⟩ : Fin m) < ⟨bi.val, hb⟩ from h)
    · have hbi : bi = Fin.last m := Fin.ext (by have := bi.isLt; rw [Fin.val_last]; omega)
      subst hbi
      rw [sigmaSplit_last n bj]
      change (sigmaFinEquiv (n ∘ Fin.castSucc) ⟨⟨ai.val, ha⟩, aj⟩).val <
        (∑ i : Fin m, n i.castSucc) + bj.val
      exact lt_of_lt_of_le ((sigmaFinEquiv (n ∘ Fin.castSucc) ⟨⟨ai.val, ha⟩, aj⟩).isLt)
        (Nat.le_add_right _ _)

theorem sigmaFinEquiv_lt_of_snd_lt {M : ℕ} (n : Fin M → ℕ)
    {i : Fin M} {a b : Fin (n i)} (h : a < b) :
    (sigmaFinEquiv n ⟨i, a⟩).val < (sigmaFinEquiv n ⟨i, b⟩).val := by
  induction M with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    dsimp only [sigmaFinEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, finCastEquiv,
      Fin.val_cast, Equiv.coe_fn_mk]
    by_cases hi : i.val < m
    · rw [sigmaSplit_lt n i a hi, sigmaSplit_lt n i b hi]
      change (sigmaFinEquiv (n ∘ Fin.castSucc) ⟨⟨i.val, hi⟩, a⟩).val <
        (sigmaFinEquiv (n ∘ Fin.castSucc) ⟨⟨i.val, hi⟩, b⟩).val
      exact ih (n ∘ Fin.castSucc) (i := ⟨i.val, hi⟩) h
    · have him : i = Fin.last m := Fin.ext (by have := i.isLt; rw [Fin.val_last]; omega)
      subst him
      rw [sigmaSplit_last n a, sigmaSplit_last n b]
      change (∑ j : Fin m, n j.castSucc) + a.val < (∑ j : Fin m, n j.castSucc) + b.val
      exact Nat.add_lt_add_left h _

end SigmaFin

/-! ## Section 2: `symOf`, Per-`(y, g)` Patterns `symActive` / `symPatterns` / `symVol`, and `allocate_yg` -/

section MeshPatterns

abbrev rkCard (J_sym : Type) [Fintype J_sym] (n_coord : ℕ) : ℕ :=
  Fintype.card (GraphIndex J_sym (Coordinates n_coord J_sym) ⊕ Coordinates n_coord J_sym)

abbrev r₂Card (J_sym : Type) [Fintype J_sym] (n_coord : ℕ) : ℕ :=
  rkCard J_sym n_coord + rkCard J_sym n_coord

abbrev r₄Card (J_sym : Type) [Fintype J_sym] (n_coord : ℕ) : ℕ :=
  r₂Card J_sym n_coord + r₂Card J_sym n_coord

/-- Map each `v : Fin r₄` to `0` (blank: Piece 1b, 2, 3, 4) or `(eJ l).succ` (Piece 1 active). -/
def symOf {J_sym : Type} [Fintype J_sym] {n_coord : ℕ}
    (e_rk : Fin (rkCard J_sym n_coord) ≃
      (GraphIndex J_sym (Coordinates n_coord J_sym) ⊕ Coordinates n_coord J_sym))
    (v : Fin (r₄Card J_sym n_coord)) : Fin (Fintype.card J_sym + 1) :=
  match finSumFinEquiv.symm v with
  | .inr _ => 0
  | .inl i =>
    match finSumFinEquiv.symm i with
    | .inr _ => 0
    | .inl u =>
      match e_rk u with
      | .inl (.inl l) => (Fintype.equivFin J_sym l).succ
      | .inl (.inr _) => 0
      | .inr _ => 0

theorem symOf_piece4 {J_sym : Type} [Fintype J_sym] {n_coord : ℕ}
    (e_rk : Fin (rkCard J_sym n_coord) ≃
      (GraphIndex J_sym (Coordinates n_coord J_sym) ⊕ Coordinates n_coord J_sym))
    (j : Fin (r₂Card J_sym n_coord)) :
    symOf e_rk (Fin.natAdd (r₂Card J_sym n_coord) j) = 0 := by
  unfold symOf
  have h1 :
      (finSumFinEquiv (m := r₂Card J_sym n_coord) (n := r₂Card J_sym n_coord)).symm
        (Fin.natAdd (r₂Card J_sym n_coord) j) = .inr j := by
    change (finSumFinEquiv.symm (finSumFinEquiv (.inr j))) = _
    rw [Equiv.symm_apply_apply]
  rw [h1]

theorem symOf_piece3 {J_sym : Type} [Fintype J_sym] {n_coord : ℕ}
    (e_rk : Fin (rkCard J_sym n_coord) ≃
      (GraphIndex J_sym (Coordinates n_coord J_sym) ⊕ Coordinates n_coord J_sym))
    (k : Fin (rkCard J_sym n_coord)) :
    symOf e_rk ((Fin.natAdd (rkCard J_sym n_coord) k).castAdd (r₂Card J_sym n_coord)) = 0 := by
  unfold symOf
  have h1 :
      (finSumFinEquiv (m := r₂Card J_sym n_coord) (n := r₂Card J_sym n_coord)).symm
        ((Fin.natAdd (rkCard J_sym n_coord) k).castAdd (r₂Card J_sym n_coord)) =
        .inl (Fin.natAdd (rkCard J_sym n_coord) k) := by
    change (finSumFinEquiv.symm (finSumFinEquiv (.inl _))) = _
    rw [Equiv.symm_apply_apply]
  have h2 :
      (finSumFinEquiv (m := rkCard J_sym n_coord) (n := rkCard J_sym n_coord)).symm
        (Fin.natAdd (rkCard J_sym n_coord) k) = .inr k := by
    change (finSumFinEquiv.symm (finSumFinEquiv (.inr k))) = _
    rw [Equiv.symm_apply_apply]
  rw [h1]
  dsimp only
  rw [h2]

theorem symOf_live_eq {J_sym : Type} [Fintype J_sym] {n_coord : ℕ}
    (e_rk : Fin (rkCard J_sym n_coord) ≃
      (GraphIndex J_sym (Coordinates n_coord J_sym) ⊕ Coordinates n_coord J_sym))
    (u : Fin (rkCard J_sym n_coord)) (l : J_sym) (he : e_rk u = .inl (.inl l)) :
    symOf e_rk ((u.castAdd (rkCard J_sym n_coord)).castAdd (r₂Card J_sym n_coord)) =
      (Fintype.equivFin J_sym l).succ := by
  unfold symOf
  have h1 :
      (finSumFinEquiv (m := r₂Card J_sym n_coord) (n := r₂Card J_sym n_coord)).symm
        ((u.castAdd (rkCard J_sym n_coord)).castAdd (r₂Card J_sym n_coord)) =
        .inl (u.castAdd (rkCard J_sym n_coord)) := by
    change (finSumFinEquiv.symm (finSumFinEquiv (.inl _))) = _
    rw [Equiv.symm_apply_apply]
  have h2 :
      (finSumFinEquiv (m := rkCard J_sym n_coord) (n := rkCard J_sym n_coord)).symm
        (u.castAdd (rkCard J_sym n_coord)) = .inl u := by
    change (finSumFinEquiv.symm (finSumFinEquiv (.inl u))) = _
    rw [Equiv.symm_apply_apply]
  rw [h1]
  dsimp only
  rw [h2]
  dsimp only
  rw [he]

section WithArrangement

variable {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym]
  [IsGalois ℚ E] {X Z M : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t_mesh : ℝ}
  {V U : J_sym → Actual E} {fee : J_sym → ℝ}
  {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
  (A : Arrangement hζ V U fee D_leaf) {n_coord : ℕ}
  (e_rk : Fin (rkCard J_sym n_coord) ≃
    (GraphIndex J_sym (Coordinates n_coord J_sym) ⊕ Coordinates n_coord J_sym))

theorem symOf_asks_zero {v : Fin (r₄Card J_sym n_coord)} (hv : symOf e_rk v = 0)
    (a : Gal(E/ℚ) × ↥A.m.s) :
    asks A e_rk a v = 0 := by
  by_contra hne
  have hpos : 0 < asks A e_rk a v := Nat.pos_of_ne_zero hne
  obtain ⟨u, l, rfl, hu, _⟩ := live_letter A e_rk a v hpos
  rw [symOf_live_eq e_rk u l hu] at hv
  exact Fin.succ_ne_zero _ hv

theorem symOf_eq_succ_iff (v : Fin (r₄Card J_sym n_coord)) (j : Fin (Fintype.card J_sym)) :
    symOf e_rk v = j.succ ↔
      ∃ u : Fin (rkCard J_sym n_coord),
        v = (u.castAdd (rkCard J_sym n_coord)).castAdd (r₂Card J_sym n_coord) ∧
        e_rk u = .inl (.inl ((Fintype.equivFin J_sym).symm j)) := by
  constructor
  · intro hv
    unfold symOf at hv
    obtain ⟨p, rfl⟩ :=
      (finSumFinEquiv (m := r₂Card J_sym n_coord) (n := r₂Card J_sym n_coord)).surjective v
    rcases p with i | j'
    · rw [Equiv.symm_apply_apply] at hv
      dsimp only at hv
      obtain ⟨q, rfl⟩ :=
        (finSumFinEquiv (m := rkCard J_sym n_coord) (n := rkCard J_sym n_coord)).surjective i
      rcases q with u | k'
      · rw [Equiv.symm_apply_apply] at hv
        dsimp only at hv
        cases he : e_rk u with
        | inl y =>
          cases y with
          | inl l =>
            rw [he] at hv
            dsimp only at hv
            have hl : Fintype.equivFin J_sym l = j := Fin.succ_inj.mp hv
            have hl' : l = (Fintype.equivFin J_sym).symm j := by
              rw [← hl, Equiv.symm_apply_apply]
            exact ⟨u, rfl, by rw [he, hl']⟩
          | inr _ =>
            rw [he] at hv
            exact absurd hv (Fin.succ_ne_zero _).symm
        | inr _ =>
          rw [he] at hv
          exact absurd hv (Fin.succ_ne_zero _).symm
      · rw [Equiv.symm_apply_apply] at hv
        exact absurd hv (Fin.succ_ne_zero _).symm
    · rw [Equiv.symm_apply_apply] at hv
      exact absurd hv (Fin.succ_ne_zero _).symm
  · rintro ⟨u, rfl, hu⟩
    rw [symOf_live_eq e_rk u _ hu, Equiv.apply_symm_apply]

theorem asks_eq_of_symOf_succ {v : Fin (r₄Card J_sym n_coord)} {j : Fin (Fintype.card J_sym)}
    (hv : symOf e_rk v = j.succ) (a : Gal(E/ℚ) × ↥A.m.s) :
    asks A e_rk a v = A.orders ((Fintype.equivFin J_sym).symm j) a.1 a.2 := by
  obtain ⟨u, rfl, hu⟩ := (symOf_eq_succ_iff e_rk v j).mp hv
  change D5.transport (Equiv.refl _)
    (D5.meshOrder A.m (fun τ x => graphOrder fun i => A.orders i τ x) e_rk a)
    ((u.castAdd (rkCard J_sym n_coord)).castAdd (r₂Card J_sym n_coord)) = _
  rw [D5.transport, D5.meshOrder]
  dsimp only [Function.comp_apply, Equiv.refl_apply]
  rw [show ((u.castAdd (rkCard J_sym n_coord)).castAdd (r₂Card J_sym n_coord)) =
        (finSumFinEquiv (m := r₂Card J_sym n_coord) (n := r₂Card J_sym n_coord))
          (.inl ((finSumFinEquiv (m := rkCard J_sym n_coord) (n := rkCard J_sym n_coord)) (.inl u)))
      from rfl,
    Equiv.symm_apply_apply, Sum.elim_inl]
  dsimp only [Function.comp_apply, Equiv.refl_apply]
  rw [D5.transport]
  dsimp only [Function.comp_apply]
  rw [Equiv.symm_apply_apply, Sum.elim_inl]
  dsimp only [Function.comp_apply, outerOrder]
  rw [hu]
  rfl

/-- Per-`(y, g)` active mesh cells for symbol `0..k_sym`. -/
@[reducible] def symActive (y : Parts X Z) (g : Gal(E/ℚ)) : Fin (Fintype.card J_sym + 1) → Finset ↥A.m.s
  | ⟨0, _⟩ => ∅
  | ⟨j + 1, hj⟩ =>
    A.m.active ((D_leaf ((Fintype.equivFin J_sym).symm ⟨j, Nat.lt_of_succ_lt_succ hj⟩)).V y) g

theorem symActive_zero (y : Parts X Z) (g : Gal(E/ℚ)) : symActive A y g 0 = ∅ := rfl

theorem symActive_succ (y : Parts X Z) (g : Gal(E/ℚ)) (j : Fin (Fintype.card J_sym)) :
    symActive A y g j.succ =
      A.m.active ((D_leaf ((Fintype.equivFin J_sym).symm j)).V y) g := rfl

/-- Per-`(y, g)` placement patterns over `symActive`. -/
@[reducible] def symPatterns (y : Parts X Z) (g : Gal(E/ℚ)) (s : Fin (Fintype.card J_sym + 1)) :
    Pattern ↥(symActive A y g s) :=
  meshPattern A.m (symActive A y g s)

/-- Volume `B_yg y g s` = total length of active mesh bands on leaf `y` and automorphism `g`. -/
@[reducible] def symVol (y : Parts X Z) (g : Gal(E/ℚ)) (s : Fin (Fintype.card J_sym + 1)) : ℝ :=
  Placement.volume (symPatterns A y g) s

theorem symVol_zero (y : Parts X Z) (g : Gal(E/ℚ)) : symVol A y g 0 = 0 := by
  unfold symVol Placement.volume symPatterns meshPattern
  dsimp only
  rw [Finset.sum_coe_sort (symActive A y g 0) (fun u => (A.m.band u).len), symActive_zero]
  exact Finset.sum_empty

theorem symVol_nonneg (y : Parts X Z) (g : Gal(E/ℚ)) (s : Fin (Fintype.card J_sym + 1)) :
    0 ≤ symVol A y g s :=
  Finset.sum_nonneg fun i _ => ((A.m.band i.val).len_pos).le

omit [Fintype J_sym] in
/-- Constant upper bound `M_B` on `symVol A y g s`, independent of `G, y, g, s`. -/
def meshMaxVol : ℝ := ∑ u : ↥A.m.s, (A.m.band u).len

omit [Fintype J_sym] in
theorem meshMaxVol_nonneg : 0 ≤ meshMaxVol A :=
  Finset.sum_nonneg fun u _ => ((A.m.band u).len_pos).le

theorem symVol_le_meshMaxVol (y : Parts X Z) (g : Gal(E/ℚ))
    (s : Fin (Fintype.card J_sym + 1)) :
    symVol A y g s ≤ meshMaxVol A := by
  unfold symVol Placement.volume symPatterns meshPattern meshMaxVol
  dsimp only
  rw [Finset.sum_coe_sort (symActive A y g s) (fun u => (A.m.band u).len)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun u _ _ => ((A.m.band u).len_pos).le

theorem asks_le_maxParts (a : Gal(E/ℚ) × ↥A.m.s) (j : Fin (r₄Card J_sym n_coord)) :
    asks A e_rk a j ≤ max (Fintype.card (Parts X Z)) 1 := by
  by_cases hj : 0 < asks A e_rk a j
  · obtain ⟨_, l, rfl, _, hask⟩ := live_letter A e_rk a j hj
    rw [hask]
    change (Finset.univ.filter fun y : Parts X Z => a.2 ∈ A.m.active ((D_leaf l).V y) a.1).card ≤ _
    exact (Finset.card_filter_le _ _).trans
      ((Finset.card_univ.trans rfl).le.trans (le_max_left _ _))
  · rw [Nat.eq_zero_of_not_pos hj]
    exact Nat.zero_le _

/-- Exact decomposition of `marked.credit` into `∑ y, ∑ g, symVol A y g (symOf e_rk v)`. -/
theorem marked_credit_update_eq_sum_symVol [DecidableEq J_sym] {G : ℕ} {σ : Type}
    (D₀ : ℝ) (J₀ : Grid G σ t_mesh)
    (r : (E →+* ℂ) → ℝ) (hr : ∀ τ, 0 < r τ)
    (d : History G σ) (p : Fin G) (z : σ) (v : Fin (r₄Card J_sym n_coord)) :
    (marked A e_rk D₀ J₀ r hr).credit (Function.update d p (some z)) p v =
      ∑ y : Parts X Z, ∑ g : Gal(E/ℚ), symVol A y g (symOf e_rk v) := by
  have hpaid :
      (marked A e_rk D₀ J₀ r hr).credit (Function.update d p (some z)) p v =
        ∑ a : Gal(E/ℚ) × ↥A.m.s, (asks A e_rk a v : ℝ) * (A.m.band a.2).len := by
    exact J₀.paid A.m (asks A e_rk) (asks_le_maxParts A e_rk)
      (discount (rkCard J_sym n_coord) D₀) r hr d p z v
  rw [hpaid]
  cases hs : symOf e_rk v using Fin.cases with
  | zero =>
    have h0 : ∀ y : Parts X Z, ∀ g : Gal(E/ℚ), symVol A y g 0 = 0 := symVol_zero A
    simp_rw [h0, Finset.sum_const_zero]
    exact Finset.sum_eq_zero fun a _ => by simp [symOf_asks_zero A e_rk hs a]
  | succ j =>
    have hord : ∀ a : Gal(E/ℚ) × ↥A.m.s,
        (asks A e_rk a v : ℝ) =
          ∑ y : Parts X Z, if a.2 ∈ symActive A y a.1 j.succ then (1 : ℝ) else 0 := by
      intro a
      rw [asks_eq_of_symOf_succ A e_rk hs a]
      unfold Arrangement.orders
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [symActive_succ]
      split_ifs <;> simp
    simp_rw [hord, Finset.sum_mul, Fintype.sum_prod_type]
    have hswap : ∀ g : Gal(E/ℚ),
        (∑ x : ↥A.m.s, ∑ y : Parts X Z,
          (if x ∈ symActive A y g j.succ then (1 : ℝ) else 0) * (A.m.band x).len) =
        ∑ y : Parts X Z, ∑ x : ↥A.m.s,
          (if x ∈ symActive A y g j.succ then (1 : ℝ) else 0) * (A.m.band x).len :=
      fun _ => Finset.sum_comm
    simp_rw [hswap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    refine Finset.sum_congr rfl fun g _ => ?_
    have hinner :
        (∑ x : ↥A.m.s, (if x ∈ symActive A y g j.succ then (1 : ℝ) else 0) * (A.m.band x).len) =
          ∑ x ∈ symActive A y g j.succ, (A.m.band x).len := by
      simp only [ite_mul, one_mul, zero_mul]
      rw [← Finset.sum_filter]
      have hf : Finset.univ.filter (fun x : ↥A.m.s => x ∈ symActive A y g j.succ) =
          symActive A y g j.succ := by
        ext x; simp
      rw [hf]
    rw [hinner]
    unfold symVol Placement.volume symPatterns meshPattern
    dsimp only
    rw [Finset.sum_coe_sort (symActive A y g j.succ) (fun u => (A.m.band u).len)]

/-- Allocation existence simultaneously across all `(y, g) : Parts X Z × Gal(E/ℚ)`. -/
theorem allocate_yg :
    ∃ (C_alloc : ℝ) (D_alloc : ℕ), 0 < C_alloc ∧ 0 < D_alloc ∧
      ∀ᶠ G : ℕ in atTop,
        ∀ (p₀ : Nat.Primes) (p : Option (Fin (Fintype.card J_sym + 1)) → Nat.Primes),
          (∀ i : Fin (Fintype.card J_sym + 1),
            periodTarget G (some i) < Real.log (p (some i)).val ∧
            Real.log (p (some i)).val < periodTarget G (some i) + 1) →
          ∀ (y : Parts X Z) (g : Gal(E/ℚ)),
            Nonempty (Allocation E C_alloc D_alloc G (Module.finrank ℚ E) p₀
              (ordinary p) (symVol A y g)) := by
  have hd_pos : 0 < Module.finrank ℚ E := Module.finrank_pos
  obtain ⟨C_alloc, D_alloc, hC, hD, ha⟩ :=
    allocate E (Fintype.card J_sym) (Module.finrank ℚ E) (meshMaxVol A) hd_pos (meshMaxVol_nonneg A)
  refine ⟨C_alloc, D_alloc, hC, hD, ?_⟩
  filter_upwards [ha] with G hG p₀ p hp y g
  exact hG p₀ (ordinary p) (symVol A y g) hp
    fun i => ⟨symVol_nonneg A y g i, symVol_le_meshMaxVol A y g i⟩

end WithArrangement
end MeshPatterns

/-! ## Section 3: Lexicographic `FillerIdx` Over `(grp, y, g, piece)` and Sums -/

section FillerIndexing

variable {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym]
  [IsGalois ℚ E] {X Z M : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t_mesh : ℝ}
  {V U : J_sym → Actual E} {fee : J_sym → ℝ}
  {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
  (A : Arrangement hζ V U fee D_leaf)

/-- Piece type for a fixed group `grp : Fin (k_sym + 1)` and pair `(y, g) : Parts X Z × Gal(E/ℚ)`. -/
@[reducible] def GroupPiece {G : ℕ} {C_alloc : ℝ} {D_alloc : ℕ} {p₀ : Nat.Primes}
    {p : Option (Fin (Fintype.card J_sym + 1)) → Nat.Primes}
    (a_yg : ∀ (y : Parts X Z) (g : Gal(E/ℚ)),
      Allocation E C_alloc D_alloc G (Module.finrank ℚ E) p₀ (ordinary p) (symVol A y g))
    (grp : Fin (Fintype.card J_sym + 1)) (y : Parts X Z) (g : Gal(E/ℚ)) : Type :=
  Fin.cases (↥(Pattern.common (symPatterns A y g)).points)
    (fun j => Fin ((a_yg y g).n j) × Fin (Module.finrank ℚ E)) grp

instance instFintypeGroupPiece {G : ℕ} {C_alloc : ℝ} {D_alloc : ℕ} {p₀ : Nat.Primes}
    {p : Option (Fin (Fintype.card J_sym + 1)) → Nat.Primes}
    (a_yg : ∀ (y : Parts X Z) (g : Gal(E/ℚ)),
      Allocation E C_alloc D_alloc G (Module.finrank ℚ E) p₀ (ordinary p) (symVol A y g))
    (grp : Fin (Fintype.card J_sym + 1)) (y : Parts X Z) (g : Gal(E/ℚ)) :
    Fintype (GroupPiece A a_yg grp y g) := by
  cases grp using Fin.cases with
  | zero =>
    change Fintype (↥(Pattern.common (symPatterns A y g)).points)
    infer_instance
  | succ j =>
    change Fintype (Fin ((a_yg y g).n j) × Fin (Module.finrank ℚ E))
    infer_instance

/-- Total number of filler pieces for a fixed `(grp, yg_idx)`. -/
def groupPairSize {G : ℕ} {C_alloc : ℝ} {D_alloc : ℕ} {p₀ : Nat.Primes}
    {p : Option (Fin (Fintype.card J_sym + 1)) → Nat.Primes}
    (a_yg : ∀ (y : Parts X Z) (g : Gal(E/ℚ)),
      Allocation E C_alloc D_alloc G (Module.finrank ℚ E) p₀ (ordinary p) (symVol A y g))
    (grp : Fin (Fintype.card J_sym + 1)) (q : Fin (Fintype.card (Parts X Z × Gal(E/ℚ)))) : ℕ :=
  let yg := (Fintype.equivFin (Parts X Z × Gal(E/ℚ))).symm q
  Fintype.card (GroupPiece A a_yg grp yg.1 yg.2)

/-- Total number of filler slots in group `grp`. -/
def groupTotal {G : ℕ} {C_alloc : ℝ} {D_alloc : ℕ} {p₀ : Nat.Primes}
    {p : Option (Fin (Fintype.card J_sym + 1)) → Nat.Primes}
    (a_yg : ∀ (y : Parts X Z) (g : Gal(E/ℚ)),
      Allocation E C_alloc D_alloc G (Module.finrank ℚ E) p₀ (ordinary p) (symVol A y g))
    (grp : Fin (Fintype.card J_sym + 1)) : ℕ :=
  ∑ q : Fin (Fintype.card (Parts X Z × Gal(E/ℚ))), groupPairSize A a_yg grp q

/-- Total filler slot count `f₁` per row `r : Fin G`. -/
def fillerCount {G : ℕ} {C_alloc : ℝ} {D_alloc : ℕ} {p₀ : Nat.Primes}
    {p : Option (Fin (Fintype.card J_sym + 1)) → Nat.Primes}
    (a_yg : ∀ (y : Parts X Z) (g : Gal(E/ℚ)),
      Allocation E C_alloc D_alloc G (Module.finrank ℚ E) p₀ (ordinary p) (symVol A y g)) : ℕ :=
  ∑ grp : Fin (Fintype.card J_sym + 1), groupTotal A a_yg grp

/-- Dependent triple type of all filler pieces across `(grp, y, g, piece)`. -/
abbrev FillerSigma {G : ℕ} {C_alloc : ℝ} {D_alloc : ℕ} {p₀ : Nat.Primes}
    {p : Option (Fin (Fintype.card J_sym + 1)) → Nat.Primes}
    (a_yg : ∀ (y : Parts X Z) (g : Gal(E/ℚ)),
      Allocation E C_alloc D_alloc G (Module.finrank ℚ E) p₀ (ordinary p) (symVol A y g)) : Type :=
  Σ grp : Fin (Fintype.card J_sym + 1), Σ y : Parts X Z, Σ g : Gal(E/ℚ), GroupPiece A a_yg grp y g

private def prodSigmaEquiv {α β : Type} (P : α → β → Type) :
    (Σ y : α, Σ g : β, P y g) ≃ (Σ yg : α × β, P yg.1 yg.2) where
  toFun s := ⟨(s.1, s.2.1), s.2.2⟩
  invFun s := ⟨s.1.1, s.1.2, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Bijection `FillerSigma A a_yg ≃ Fin (fillerCount A a_yg)` ordered with `grp` first. -/
def eFiller {G : ℕ} {C_alloc : ℝ} {D_alloc : ℕ} {p₀ : Nat.Primes}
    {p : Option (Fin (Fintype.card J_sym + 1)) → Nat.Primes}
    (a_yg : ∀ (y : Parts X Z) (g : Gal(E/ℚ)),
      Allocation E C_alloc D_alloc G (Module.finrank ℚ E) p₀ (ordinary p) (symVol A y g)) :
    FillerSigma A a_yg ≃ Fin (fillerCount A a_yg) :=
  let eYG := Fintype.equivFin (Parts X Z × Gal(E/ℚ))
  let eInner (grp : Fin (Fintype.card J_sym + 1)) :
      (Σ y : Parts X Z, Σ g : Gal(E/ℚ), GroupPiece A a_yg grp y g) ≃
        Fin (groupTotal A a_yg grp) :=
    ((prodSigmaEquiv (GroupPiece A a_yg grp)).trans
      ((Equiv.sigmaCongr eYG fun yg =>
        Equiv.cast (congrArg (fun (p : Parts X Z × Gal(E/ℚ)) =>
          GroupPiece A a_yg grp p.1 p.2) (eYG.symm_apply_apply yg).symm)).trans
        ((Equiv.sigmaCongrRight fun q =>
          Fintype.equivFin (GroupPiece A a_yg grp (eYG.symm q).1 (eYG.symm q).2)).trans
          (sigmaFinEquiv (groupPairSize A a_yg grp)))))
  (Equiv.sigmaCongrRight eInner).trans (sigmaFinEquiv (groupTotal A a_yg))

def fillerGrp {G : ℕ} {C_alloc : ℝ} {D_alloc : ℕ} {p₀ : Nat.Primes}
    {p : Option (Fin (Fintype.card J_sym + 1)) → Nat.Primes}
    (a_yg : ∀ (y : Parts X Z) (g : Gal(E/ℚ)),
      Allocation E C_alloc D_alloc G (Module.finrank ℚ E) p₀ (ordinary p) (symVol A y g))
    (idx : Fin (fillerCount A a_yg)) : Fin (Fintype.card J_sym + 1) :=
  ((eFiller A a_yg).symm idx).1

theorem fillerGrp_lt_imp_lt {G : ℕ} {C_alloc : ℝ} {D_alloc : ℕ} {p₀ : Nat.Primes}
    {p : Option (Fin (Fintype.card J_sym + 1)) → Nat.Primes}
    (a_yg : ∀ (y : Parts X Z) (g : Gal(E/ℚ)),
      Allocation E C_alloc D_alloc G (Module.finrank ℚ E) p₀ (ordinary p) (symVol A y g))
    {i j : Fin (fillerCount A a_yg)} (h : fillerGrp A a_yg i < fillerGrp A a_yg j) :
    i < j := by
  let a := (eFiller A a_yg).symm i
  let b := (eFiller A a_yg).symm j
  have ha : i = eFiller A a_yg a := ((eFiller A a_yg).apply_symm_apply i).symm
  have hb : j = eFiller A a_yg b := ((eFiller A a_yg).apply_symm_apply j).symm
  rw [Fin.lt_def, ha, hb]
  dsimp only [eFiller, Equiv.trans_apply]
  exact sigmaFinEquiv_lt_of_fst_lt (groupTotal A a_yg)
    (show a.1 < b.1 from h)

/-- Index of a group-`0` (`Pattern.common`) piece `(y, g, c)`. -/
def commonFillerIdx {G : ℕ} {C_alloc : ℝ} {D_alloc : ℕ} {p₀ : Nat.Primes}
    {p : Option (Fin (Fintype.card J_sym + 1)) → Nat.Primes}
    (a_yg : ∀ (y : Parts X Z) (g : Gal(E/ℚ)),
      Allocation E C_alloc D_alloc G (Module.finrank ℚ E) p₀ (ordinary p) (symVol A y g))
    (y : Parts X Z) (g : Gal(E/ℚ))
    (c : ↥(Pattern.common (symPatterns A y g)).points) :
    Fin (fillerCount A a_yg) :=
  eFiller A a_yg ⟨0, y, g, c⟩

theorem fillerGrp_commonFillerIdx {G : ℕ} {C_alloc : ℝ} {D_alloc : ℕ} {p₀ : Nat.Primes}
    {p : Option (Fin (Fintype.card J_sym + 1)) → Nat.Primes}
    (a_yg : ∀ (y : Parts X Z) (g : Gal(E/ℚ)),
      Allocation E C_alloc D_alloc G (Module.finrank ℚ E) p₀ (ordinary p) (symVol A y g))
    (y : Parts X Z) (g : Gal(E/ℚ))
    (c : ↥(Pattern.common (symPatterns A y g)).points) :
    fillerGrp A a_yg (commonFillerIdx A a_yg y g c) = 0 := by
  simp [fillerGrp, commonFillerIdx]

/-- Index of a group-`j.succ` (`RunIndex`) piece `(j, y, g, i, d)`. -/
def runFillerIdx {G : ℕ} {C_alloc : ℝ} {D_alloc : ℕ} {p₀ : Nat.Primes}
    {p : Option (Fin (Fintype.card J_sym + 1)) → Nat.Primes}
    (a_yg : ∀ (y : Parts X Z) (g : Gal(E/ℚ)),
      Allocation E C_alloc D_alloc G (Module.finrank ℚ E) p₀ (ordinary p) (symVol A y g))
    (j : Fin (Fintype.card J_sym)) (y : Parts X Z) (g : Gal(E/ℚ))
    (i : Fin ((a_yg y g).n j)) (d : Fin (Module.finrank ℚ E)) :
    Fin (fillerCount A a_yg) :=
  eFiller A a_yg ⟨j.succ, y, g, (i, d)⟩

theorem fillerGrp_runFillerIdx {G : ℕ} {C_alloc : ℝ} {D_alloc : ℕ} {p₀ : Nat.Primes}
    {p : Option (Fin (Fintype.card J_sym + 1)) → Nat.Primes}
    (a_yg : ∀ (y : Parts X Z) (g : Gal(E/ℚ)),
      Allocation E C_alloc D_alloc G (Module.finrank ℚ E) p₀ (ordinary p) (symVol A y g))
    (j : Fin (Fintype.card J_sym)) (y : Parts X Z) (g : Gal(E/ℚ))
    (i : Fin ((a_yg y g).n j)) (d : Fin (Module.finrank ℚ E)) :
    fillerGrp A a_yg (runFillerIdx A a_yg j y g i d) = j.succ := by
  simp [fillerGrp, runFillerIdx]

theorem runFillerIdx_lt_of_pair {G : ℕ} {C_alloc : ℝ} {D_alloc : ℕ} {p₀ : Nat.Primes}
    {p : Option (Fin (Fintype.card J_sym + 1)) → Nat.Primes}
    (a_yg : ∀ (y : Parts X Z) (g : Gal(E/ℚ)),
      Allocation E C_alloc D_alloc G (Module.finrank ℚ E) p₀ (ordinary p) (symVol A y g))
    {j₁ j₂ : Fin (Fintype.card J_sym)} {y₁ y₂ : Parts X Z} {g₁ g₂ : Gal(E/ℚ)}
    {i₁ : Fin ((a_yg y₁ g₁).n j₁)} {i₂ : Fin ((a_yg y₂ g₂).n j₂)}
    {d₁ d₂ : Fin (Module.finrank ℚ E)} (h : j₁ < j₂) :
    runFillerIdx A a_yg j₁ y₁ g₁ i₁ d₁ < runFillerIdx A a_yg j₂ y₂ g₂ i₂ d₂ :=
  fillerGrp_lt_imp_lt A a_yg (by
    rw [fillerGrp_runFillerIdx, fillerGrp_runFillerIdx]
    exact Fin.succ_lt_succ_iff.mpr h)

theorem fillerCount_pos [Nonempty (Parts X Z)] {G : ℕ} {C_alloc : ℝ} {D_alloc : ℕ} {p₀ : Nat.Primes}
    {p : Option (Fin (Fintype.card J_sym + 1)) → Nat.Primes}
    (a_yg : ∀ (y : Parts X Z) (g : Gal(E/ℚ)),
      Allocation E C_alloc D_alloc G (Module.finrank ℚ E) p₀ (ordinary p) (symVol A y g)) :
    0 < fillerCount A a_yg := by
  let y₀ : Parts X Z := Classical.arbitrary (Parts X Z)
  let c₀ : ↥(Pattern.common (symPatterns A y₀ (1 : Gal(E/ℚ)))).points :=
    ⟨0, (Pattern.common _).zero⟩
  exact (commonFillerIdx A a_yg y₀ (1 : Gal(E/ℚ)) c₀).pos

/-- Largest `Fin f₁` index whose group is `≤ s`. -/
def maxFillerIdxLe [Nonempty (Parts X Z)] {G : ℕ} {C_alloc : ℝ} {D_alloc : ℕ} {p₀ : Nat.Primes}
    {p : Option (Fin (Fintype.card J_sym + 1)) → Nat.Primes}
    (a_yg : ∀ (y : Parts X Z) (g : Gal(E/ℚ)),
      Allocation E C_alloc D_alloc G (Module.finrank ℚ E) p₀ (ordinary p) (symVol A y g))
    (s : Fin (Fintype.card J_sym + 1)) : Fin (fillerCount A a_yg) :=
  let S : Finset (Fin (fillerCount A a_yg)) :=
    Finset.univ.filter fun idx => fillerGrp A a_yg idx ≤ s
  have hS : S.Nonempty := by
    let y₀ : Parts X Z := Classical.arbitrary (Parts X Z)
    let c₀ : ↥(Pattern.common (symPatterns A y₀ (1 : Gal(E/ℚ)))).points :=
      ⟨0, (Pattern.common _).zero⟩
    refine ⟨commonFillerIdx A a_yg y₀ (1 : Gal(E/ℚ)) c₀, ?_⟩
    simp [S, fillerGrp_commonFillerIdx]
  S.max' hS

theorem maxFillerIdxLe_grp [Nonempty (Parts X Z)] {G : ℕ} {C_alloc : ℝ} {D_alloc : ℕ}
    {p₀ : Nat.Primes} {p : Option (Fin (Fintype.card J_sym + 1)) → Nat.Primes}
    (a_yg : ∀ (y : Parts X Z) (g : Gal(E/ℚ)),
      Allocation E C_alloc D_alloc G (Module.finrank ℚ E) p₀ (ordinary p) (symVol A y g))
    (s : Fin (Fintype.card J_sym + 1)) :
    fillerGrp A a_yg (maxFillerIdxLe A a_yg s) ≤ s := by
  unfold maxFillerIdxLe
  set S : Finset (Fin (fillerCount A a_yg)) :=
    Finset.univ.filter fun idx => fillerGrp A a_yg idx ≤ s
  have hS : S.Nonempty := by
    let y₀ : Parts X Z := Classical.arbitrary (Parts X Z)
    let c₀ : ↥(Pattern.common (symPatterns A y₀ (1 : Gal(E/ℚ)))).points :=
      ⟨0, (Pattern.common _).zero⟩
    exact ⟨commonFillerIdx A a_yg y₀ 1 c₀, by simp [S, fillerGrp_commonFillerIdx]⟩
  exact (Finset.mem_filter.mp (Finset.max'_mem S hS)).2

theorem le_maxFillerIdxLe [Nonempty (Parts X Z)] {G : ℕ} {C_alloc : ℝ} {D_alloc : ℕ}
    {p₀ : Nat.Primes} {p : Option (Fin (Fintype.card J_sym + 1)) → Nat.Primes}
    (a_yg : ∀ (y : Parts X Z) (g : Gal(E/ℚ)),
      Allocation E C_alloc D_alloc G (Module.finrank ℚ E) p₀ (ordinary p) (symVol A y g))
    (s : Fin (Fintype.card J_sym + 1)) {idx : Fin (fillerCount A a_yg)}
    (hidx : fillerGrp A a_yg idx ≤ s) :
    idx ≤ maxFillerIdxLe A a_yg s := by
  unfold maxFillerIdxLe
  exact Finset.le_max' _ idx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx⟩)

theorem maxFillerIdxLe_lt [Nonempty (Parts X Z)] {G : ℕ} {C_alloc : ℝ} {D_alloc : ℕ}
    {p₀ : Nat.Primes} {p : Option (Fin (Fintype.card J_sym + 1)) → Nat.Primes}
    (a_yg : ∀ (y : Parts X Z) (g : Gal(E/ℚ)),
      Allocation E C_alloc D_alloc G (Module.finrank ℚ E) p₀ (ordinary p) (symVol A y g))
    (s : Fin (Fintype.card J_sym + 1)) {idx : Fin (fillerCount A a_yg)}
    (hidx : s < fillerGrp A a_yg idx) :
    maxFillerIdxLe A a_yg s < idx :=
  fillerGrp_lt_imp_lt A a_yg (lt_of_le_of_lt (maxFillerIdxLe_grp A a_yg s) hidx)

/-- Width of a filler piece, independent of row `r : Fin G`. -/
def fillerWidthOfSigma {G : ℕ} {C_alloc : ℝ} {D_alloc : ℕ} {p₀ : Nat.Primes}
    {p : Option (Fin (Fintype.card J_sym + 1)) → Nat.Primes}
    (a_yg : ∀ (y : Parts X Z) (g : Gal(E/ℚ)),
      Allocation E C_alloc D_alloc G (Module.finrank ℚ E) p₀ (ordinary p) (symVol A y g))
    (hr : 0 < ordinary p 0) (hT : Real.log t_mesh ≤ ordinary p 0)
    (s : FillerSigma A a_yg) : ℝ :=
  match s with
  | ⟨grp, y, g, piece⟩ =>
    Fin.cases
      (fun (c : ↥(Pattern.common (symPatterns A y g)).points) =>
        (Pattern.common (symPatterns A y g)).width
          (Pattern.common_lt (symPatterns A y g) hr (mesh_start A.m _ hT)) c)
      (fun j (pr : Fin ((a_yg y g).n j) × Fin (Module.finrank ℚ E)) =>
        (a_yg y g).w j pr.1)
      grp piece

def fillerWidth {G : ℕ} {C_alloc : ℝ} {D_alloc : ℕ} {p₀ : Nat.Primes}
    {p : Option (Fin (Fintype.card J_sym + 1)) → Nat.Primes}
    (a_yg : ∀ (y : Parts X Z) (g : Gal(E/ℚ)),
      Allocation E C_alloc D_alloc G (Module.finrank ℚ E) p₀ (ordinary p) (symVol A y g))
    (hr : 0 < ordinary p 0) (hT : Real.log t_mesh ≤ ordinary p 0)
    (idx : Fin (fillerCount A a_yg)) : ℝ :=
  fillerWidthOfSigma A a_yg hr hT ((eFiller A a_yg).symm idx)

theorem fillerWidth_pos {G : ℕ} {C_alloc : ℝ} {D_alloc : ℕ} {p₀ : Nat.Primes}
    {p : Option (Fin (Fintype.card J_sym + 1)) → Nat.Primes}
    (a_yg : ∀ (y : Parts X Z) (g : Gal(E/ℚ)),
      Allocation E C_alloc D_alloc G (Module.finrank ℚ E) p₀ (ordinary p) (symVol A y g))
    (hr : 0 < ordinary p 0) (hT : Real.log t_mesh ≤ ordinary p 0)
    (idx : Fin (fillerCount A a_yg)) :
    0 < fillerWidth A a_yg hr hT idx := by
  unfold fillerWidth
  rcases (eFiller A a_yg).symm idx with ⟨grp, y, g, piece⟩
  cases grp using Fin.cases with
  | zero =>
    exact (Pattern.common (symPatterns A y g)).pos
      (Pattern.common_lt (symPatterns A y g) hr (mesh_start A.m _ hT)) piece
  | succ j =>
    change 0 < (a_yg y g).w j piece.1
    have hv := (a_yg y g).valid j piece.1
    have hlog_nn : 0 ≤ 4 * (Real.log G) ^ 2 := by positivity
    exact lt_of_le_of_lt hlog_nn (hv.2.2.1.trans_le hv.2.2.2.1)

theorem fillerWidth_le {G : ℕ} {C_alloc : ℝ} {D_alloc : ℕ} {p₀ : Nat.Primes}
    {p : Option (Fin (Fintype.card J_sym + 1)) → Nat.Primes}
    (a_yg : ∀ (y : Parts X Z) (g : Gal(E/ℚ)),
      Allocation E C_alloc D_alloc G (Module.finrank ℚ E) p₀ (ordinary p) (symVol A y g))
    (hr : 0 < ordinary p 0) (hT : Real.log t_mesh ≤ ordinary p 0)
    (hord : ∀ s : Fin (Fintype.card J_sym + 1), ordinary p s ≤ (G : ℝ) / 4)
    (hincr : ∀ (y : Parts X Z) (g : Gal(E/ℚ)) (j : Fin (Fintype.card J_sym)),
      increment (ordinary p) (symVol A y g) j / (Module.finrank ℚ E : ℝ) ≤ (G : ℝ) / 2)
    (idx : Fin (fillerCount A a_yg)) :
    fillerWidth A a_yg hr hT idx ≤ (G : ℝ) / 2 := by
  unfold fillerWidth
  rcases (eFiller A a_yg).symm idx with ⟨grp, y, g, piece⟩
  cases grp using Fin.cases with
  | zero =>
    change (Pattern.common (symPatterns A y g)).width
        (Pattern.common_lt (symPatterns A y g) hr (mesh_start A.m _ hT)) piece ≤ _
    have htot := (Pattern.common (symPatterns A y g)).total
      (Pattern.common_lt (symPatterns A y g) hr (mesh_start A.m _ hT))
    have hlt : (Pattern.common (symPatterns A y g)).width
        (Pattern.common_lt (symPatterns A y g) hr (mesh_start A.m _ hT)) piece ≤
        ordinary p 0 :=
      (Finset.single_le_sum (fun c _ => ((Pattern.common _).pos _ c).le)
        (Finset.mem_univ piece)).trans_eq htot
    linarith [hlt, hr, hord 0]
  | succ j =>
    change (a_yg y g).w j piece.1 ≤ _
    exact (run_width (symPatterns A y g) (a_yg y g) j piece.1).2.trans (hincr y g j)

theorem sum_fillerWidth_eq {G : ℕ} {C_alloc : ℝ} {D_alloc : ℕ} {p₀ : Nat.Primes}
    {p : Option (Fin (Fintype.card J_sym + 1)) → Nat.Primes}
    (a_yg : ∀ (y : Parts X Z) (g : Gal(E/ℚ)),
      Allocation E C_alloc D_alloc G (Module.finrank ℚ E) p₀ (ordinary p) (symVol A y g))
    (hr : 0 < ordinary p 0) (hT : Real.log t_mesh ≤ ordinary p 0) :
    ∑ idx : Fin (fillerCount A a_yg), fillerWidth A a_yg hr hT idx =
      ∑ y : Parts X Z, ∑ g : Gal(E/ℚ),
        (ordinary p (Fin.last (Fintype.card J_sym)) -
          symVol A y g (Fin.last (Fintype.card J_sym))) := by
  unfold fillerWidth
  rw [Equiv.sum_comp (eFiller A a_yg).symm (fillerWidthOfSigma A a_yg hr hT)]
  rw [Fintype.sum_sigma]
  rw [Fin.sum_univ_succ]
  have hgrp0 :
      (∑ x : Σ y : Parts X Z, Σ g : Gal(E/ℚ), GroupPiece A a_yg 0 y g,
        fillerWidthOfSigma A a_yg hr hT ⟨0, x⟩) =
      ∑ y : Parts X Z, ∑ g : Gal(E/ℚ), ordinary p 0 := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun g _ => ?_
    exact (Pattern.common (symPatterns A y g)).total
      (Pattern.common_lt (symPatterns A y g) hr (mesh_start A.m _ hT))
  have hgrp_succ : ∀ j : Fin (Fintype.card J_sym),
      (∑ x : Σ y : Parts X Z, Σ g : Gal(E/ℚ), GroupPiece A a_yg j.succ y g,
        fillerWidthOfSigma A a_yg hr hT ⟨j.succ, x⟩) =
      ∑ y : Parts X Z, ∑ g : Gal(E/ℚ), increment (ordinary p) (symVol A y g) j := by
    intro j
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun g _ => ?_
    change (∑ p_pair : Fin ((a_yg y g).n j) × Fin (Module.finrank ℚ E),
      (a_yg y g).w j p_pair.1) = _
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum, (a_yg y g).total j]
    have hd : (Module.finrank ℚ E : ℝ) ≠ 0 := by
      have : 0 < Module.finrank ℚ E := Module.finrank_pos
      positivity
    exact mul_div_cancel₀ _ hd
  rw [hgrp0]
  simp_rw [hgrp_succ]
  rw [Finset.sum_comm (s := (univ : Finset (Fin (Fintype.card J_sym)))) (t := (univ : Finset (Parts X Z)))]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm (s := (univ : Finset (Fin (Fintype.card J_sym)))) (t := (univ : Finset Gal(E/ℚ)))]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hinc := sum_increment (ordinary p) (symVol A y g)
    (Fin.last (Fintype.card J_sym)) (symVol_zero A y g)
  have hsame :
      (∑ j : Fin (Fintype.card J_sym), increment (ordinary p) (symVol A y g) j) =
        ∑ j : Fin (Fin.last (Fintype.card J_sym)).val,
          increment (ordinary p) (symVol A y g) (earlier (Fin.last (Fintype.card J_sym)) j) :=
    rfl
  linarith [hinc, hsame]

theorem fillerCount_eventually_le (D_alloc : ℕ) :
    ∀ᶠ G : ℕ in atTop,
      ∀ {C_alloc : ℝ} {p₀ : Nat.Primes}
        {p : Option (Fin (Fintype.card J_sym + 1)) → Nat.Primes}
        (a_yg : ∀ (y : Parts X Z) (g : Gal(E/ℚ)),
          Allocation E C_alloc D_alloc G (Module.finrank ℚ E) p₀ (ordinary p) (symVol A y g)),
        fillerCount A a_yg ≤ G := by
  let L0 : ℝ :=
    ∑ y : Parts X Z, ∑ g : Gal(E/ℚ), ((Pattern.common (symPatterns A y g)).points.card : ℝ)
  let L4 : ℝ := (Fintype.card (Parts X Z × Gal(E/ℚ)) : ℝ) * (Fintype.card J_sym : ℝ) *
    ((25 * (D_alloc : ℝ) + 1) * (Module.finrank ℚ E : ℝ))
  let L := L0 + L4
  filter_upwards [offer_small L 4, go.eventually (eventually_ge_atTop 1)] with G hG hlog1
    C_alloc p₀ p a_yg
  change 1 ≤ Real.log G at hlog1
  have hlog4 : 1 ≤ (Real.log G) ^ 4 := one_le_pow₀ hlog1
  have hsum : (fillerCount A a_yg : ℝ) ≤ L * (Real.log G) ^ 4 := by
    unfold fillerCount groupTotal groupPairSize
    push_cast
    rw [Fin.sum_univ_succ]
    have h0 :
        (∑ q : Fin (Fintype.card (Parts X Z × Gal(E/ℚ))),
          ((Fintype.card (GroupPiece A a_yg 0
            ((Fintype.equivFin (Parts X Z × Gal(E/ℚ))).symm q).1
            ((Fintype.equivFin (Parts X Z × Gal(E/ℚ))).symm q).2) : ℕ) : ℝ)) = L0 := by
      have hcard0 : ∀ yg : Parts X Z × Gal(E/ℚ),
          ((Fintype.card (GroupPiece A a_yg 0 yg.1 yg.2) : ℕ) : ℝ) =
            ((Pattern.common (symPatterns A yg.1 yg.2)).points.card : ℝ) := fun yg => by
        exact_mod_cast (Fintype.card_congr (Equiv.refl _)).trans (Fintype.card_coe _)
      simp_rw [hcard0]
      rw [Equiv.sum_comp (Fintype.equivFin (Parts X Z × Gal(E/ℚ))).symm
        (fun yg : Parts X Z × Gal(E/ℚ) =>
          ((Pattern.common (symPatterns A yg.1 yg.2)).points.card : ℝ))]
      rw [Fintype.sum_prod_type]
    have hs :
        (∑ j : Fin (Fintype.card J_sym),
          ∑ q : Fin (Fintype.card (Parts X Z × Gal(E/ℚ))),
          ((Fintype.card (GroupPiece A a_yg j.succ
            ((Fintype.equivFin (Parts X Z × Gal(E/ℚ))).symm q).1
            ((Fintype.equivFin (Parts X Z × Gal(E/ℚ))).symm q).2) : ℕ) : ℝ)) ≤
          L4 * (Real.log G) ^ 4 := by
      have hterm : ∀ (j : Fin (Fintype.card J_sym))
          (q : Fin (Fintype.card (Parts X Z × Gal(E/ℚ)))),
          ((Fintype.card (GroupPiece A a_yg j.succ
            ((Fintype.equivFin (Parts X Z × Gal(E/ℚ))).symm q).1
            ((Fintype.equivFin (Parts X Z × Gal(E/ℚ))).symm q).2) : ℕ) : ℝ) ≤
            (25 * (D_alloc : ℝ) + 1) * (Module.finrank ℚ E : ℝ) * (Real.log G) ^ 4 := by
        intro j q
        let yg := (Fintype.equivFin (Parts X Z × Gal(E/ℚ))).symm q
        have hcardj :
            Fintype.card (GroupPiece A a_yg j.succ yg.1 yg.2) =
              (a_yg yg.1 yg.2).n j * Module.finrank ℚ E := by
          exact (Fintype.card_congr (Equiv.refl (Fin ((a_yg yg.1 yg.2).n j) × Fin (Module.finrank ℚ E)))).trans
            (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])
        rw [hcardj]
        push_cast
        have hsz := (a_yg yg.1 yg.2).size j
        calc
          ((a_yg yg.1 yg.2).n j : ℝ) * (Module.finrank ℚ E : ℝ)
              ≤ ((25 * (D_alloc : ℝ) + 1) * (Real.log G) ^ 4) * (Module.finrank ℚ E : ℝ) :=
            mul_le_mul_of_nonneg_right hsz (by positivity)
          _ = (25 * (D_alloc : ℝ) + 1) * (Module.finrank ℚ E : ℝ) * (Real.log G) ^ 4 := by ring
      refine (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun q _ => hterm j q).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      apply le_of_eq
      dsimp only [L4]
      ring
    have hL0 : L0 ≤ L0 * (Real.log G) ^ 4 :=
      le_mul_of_one_le_right (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) hlog4
    change _ + _ ≤ L * (Real.log G) ^ 4
    dsimp only [L]
    nlinarith [h0, hs, hL0]
  exact_mod_cast hsum.trans hG

end FillerIndexing

/-! ## Section 4: Single-Leaf Cycle Pass, Completion Pass, `jointPasses`, Windows, Legal, and Includes -/

section JointPasses

/-- Equivalence `Fin (Module.finrank ℚ E) ≃ Gal(E/ℚ)` for a Galois number field `E/ℚ`. -/
def galEquiv (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] :
    Fin (Module.finrank ℚ E) ≃ Gal(E/ℚ) :=
  (finCastEquiv (by rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank])).trans
    (Fintype.equivFin Gal(E/ℚ)).symm

/-- Leaf-projected `CycleIx` for `ι₀ = P_leaf × Fin n_kit`. -/
def LeafPairIx {α β : Type} (y₀ : α) (p : α × β) : Type :=
  PLift (p.1 = y₀)

instance instFintypeLeafPairIx {α β : Type} (y₀ : α) (p : α × β) :
    Fintype (LeafPairIx y₀ p) := by
  unfold LeafPairIx
  infer_instance

instance instSubsingletonLeafPairIx {α β : Type} (y₀ : α) (p : α × β) :
    Subsingleton (LeafPairIx y₀ p) :=
  ⟨fun a b => by cases a; cases b; rfl⟩

/-- Step on `Parts X Z × Fin n_kit` acting by `s_cyc` on `(y₀, _)` and `emptyStep` elsewhere. -/
def leafPairStepAt {K α β : Type} [Field K] [NumberField K]
    {v_cyc : FinPlace K} (s_cyc : Step v_cyc Unit) (he : v_cyc.e = 1) (hf : v_cyc.f = 1)
    (y₀ : α) (p : α × β) : Step v_cyc (LeafPairIx y₀ p) :=
  if h : p.1 = y₀ then
    { g := fun _ => s_cyc.g ()
      distinct := fun a b _ => Subsingleton.elim a b
      factor := s_cyc.factor
      principal := by
        let _ : Unique (LeafPairIx y₀ p) := ⟨⟨PLift.up h⟩, fun _ => Subsingleton.elim _ _⟩
        rw [Fintype.prod_unique, s_cyc.principal, Fintype.prod_unique] }
  else
    letI : IsEmpty (LeafPairIx y₀ p) := ⟨fun q => h q.down⟩
    emptyStep he hf

theorem leafPairStepAt_factor {K α β : Type} [Field K] [NumberField K]
    {v_cyc : FinPlace K} (s_cyc : Step v_cyc Unit) (he : v_cyc.e = 1) (hf : v_cyc.f = 1)
    (y₀ : α) (p : α × β) :
    (leafPairStepAt s_cyc he hf y₀ p).factor = if p.1 = y₀ then s_cyc.factor else 1 := by
  unfold leafPairStepAt
  split_ifs with h
  · rfl
  · rfl

theorem leafPairStepAt_g {K α β : Type} [Field K] [NumberField K]
    {v_cyc : FinPlace K} (s_cyc : Step v_cyc Unit) (he : v_cyc.e = 1) (hf : v_cyc.f = 1)
    (y₀ : α) (p : α × β) (h : p.1 = y₀) :
    (leafPairStepAt s_cyc he hf y₀ p).g (PLift.up h) = s_cyc.g () := by
  unfold leafPairStepAt
  rw [dite_eq_left_of_eq_true (eq_true h)]

private theorem grid_eps_sq_le_eps (G : ℕ) : (eps G) ^ 2 ≤ eps G := by
  have h0 : 0 ≤ eps G := (eps_pos G).le
  have h1 : eps G ≤ 1 := by
    unfold eps
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (Real.log G)])
  nlinarith only [h0, h1]

@[reducible] private def leafRawCyclePass {K P_leaf : Type} [Field K] [NumberField K] {n_kit G : ℕ}
    (p_fn : PUnit.{1} → P_leaf → Fin n_kit → P_leaf × Fin n_kit)
    (hp_fn : ∀ q l i, (p_fn q l i).1 = l)
    {v_cyc : FinPlace K} (s_cyc : Step v_cyc Unit)
    (he : v_cyc.e = 1) (hf : v_cyc.f = 1) (hu_disc : v_cyc.abv (discr K) = 1)
    (y₀ : P_leaf) {t_top w : ℝ} (x_f : ℝ)
    (ht : 0 < t_top) (hw : 0 < w)
    (hl : Real.log v_cyc.resPrime.val ≤ w) (hp1 : 1 ≤ Real.log v_cyc.resPrime.val)
    (hlog_t : Real.log t_top + w + eps G ≤ (G : ℝ)) :
    Pass K (P_leaf × Fin n_kit) p_fn t_top :=
  let s := leafPairStepAt s_cyc he hf y₀
  have hlow : ∀ (j : P_leaf × Fin n_kit) (_ : LeafPairIx y₀ j),
      t_top * (padded G (interval x_f w hw)).hi ≤ Real.exp (x_f + G) * Real.log v_cyc.resPrime.val := by
    intro _ _
    refine le_trans ?_ (le_mul_of_one_le_right (Real.exp_pos _).le hp1)
    apply (Real.log_le_log_iff (mul_pos ht (padded G _).hi_pos) (Real.exp_pos _)).mp
    rw [Real.log_mul ht.ne' (padded G _).hi_pos.ne', (padded_log G _).2, interval_length,
      show Real.log (interval x_f w hw).lo = x_f from Real.log_exp x_f, Real.log_exp]
    linarith only [hlog_t]
  { v := v_cyc
    ix := LeafPairIx y₀
    s := s
    κ := Real.exp (x_f + G)
    pos := Real.exp_pos _
    unit := hu_disc
    m := fun l => if l = y₀ then s_cyc.factor else 1
    common := fun q l i => by
      rw [leafPairStepAt_factor, hp_fn]
    tiles := Alphabet.filler s he hf (fun _ _ => x_f) hw hl hlow }

/-- Single-leaf cycle pass with `padded G` tiles on `ι₀ = P_leaf × Fin n_kit`. -/
def leafCyclePass {K P_leaf : Type} [Field K] [NumberField K] {n_kit G : ℕ}
    (p_fn : PUnit.{1} → P_leaf → Fin n_kit → P_leaf × Fin n_kit)
    (hp_fn : ∀ q l i, (p_fn q l i).1 = l)
    {v_cyc : FinPlace K} (s_cyc : Step v_cyc Unit)
    (he : v_cyc.e = 1) (hf : v_cyc.f = 1) (hu_disc : v_cyc.abv (discr K) = 1)
    (y₀ : P_leaf) {t_top w : ℝ} (x_f : ℝ)
    (ht : 0 < t_top) (hw : 0 < w)
    (hl : Real.log v_cyc.resPrime.val ≤ w) (hp1 : 1 ≤ Real.log v_cyc.resPrime.val)
    (hlog_t : Real.log t_top + w + eps G ≤ (G : ℝ)) :
    Pass K (P_leaf × Fin n_kit) p_fn t_top :=
  leafRawCyclePass p_fn hp_fn s_cyc he hf hu_disc y₀ x_f ht hw hl hp1 hlog_t

theorem leafCyclePass_v {K P_leaf : Type} [Field K] [NumberField K] {n_kit G : ℕ}
    (p_fn : PUnit.{1} → P_leaf → Fin n_kit → P_leaf × Fin n_kit)
    (hp_fn : ∀ q l i, (p_fn q l i).1 = l)
    {v_cyc : FinPlace K} (s_cyc : Step v_cyc Unit)
    (he : v_cyc.e = 1) (hf : v_cyc.f = 1) (hu_disc : v_cyc.abv (discr K) = 1)
    (y₀ : P_leaf) {t_top w : ℝ} (x_f : ℝ)
    (ht : 0 < t_top) (hw : 0 < w)
    (hl : Real.log v_cyc.resPrime.val ≤ w) (hp1 : 1 ≤ Real.log v_cyc.resPrime.val)
    (hlog_t : Real.log t_top + w + eps G ≤ (G : ℝ)) :
    (leafCyclePass p_fn hp_fn s_cyc he hf hu_disc y₀ x_f ht hw hl hp1 hlog_t).v = v_cyc :=
  rfl

theorem leafCyclePass_κ {K P_leaf : Type} [Field K] [NumberField K] {n_kit G : ℕ}
    (p_fn : PUnit.{1} → P_leaf → Fin n_kit → P_leaf × Fin n_kit)
    (hp_fn : ∀ q l i, (p_fn q l i).1 = l)
    {v_cyc : FinPlace K} (s_cyc : Step v_cyc Unit)
    (he : v_cyc.e = 1) (hf : v_cyc.f = 1) (hu_disc : v_cyc.abv (discr K) = 1)
    (y₀ : P_leaf) {t_top w : ℝ} (x_f : ℝ)
    (ht : 0 < t_top) (hw : 0 < w)
    (hl : Real.log v_cyc.resPrime.val ≤ w) (hp1 : 1 ≤ Real.log v_cyc.resPrime.val)
    (hlog_t : Real.log t_top + w + eps G ≤ (G : ℝ)) :
    (leafCyclePass p_fn hp_fn s_cyc he hf hu_disc y₀ x_f ht hw hl hp1 hlog_t).κ = Real.exp (x_f + G) :=
  rfl

theorem leafCyclePass_s_factor {K P_leaf : Type} [Field K] [NumberField K] {n_kit G : ℕ}
    (p_fn : PUnit.{1} → P_leaf → Fin n_kit → P_leaf × Fin n_kit)
    (hp_fn : ∀ q l i, (p_fn q l i).1 = l)
    {v_cyc : FinPlace K} (s_cyc : Step v_cyc Unit)
    (he : v_cyc.e = 1) (hf : v_cyc.f = 1) (hu_disc : v_cyc.abv (discr K) = 1)
    (y₀ : P_leaf) {t_top w : ℝ} (x_f : ℝ)
    (ht : 0 < t_top) (hw : 0 < w)
    (hl : Real.log v_cyc.resPrime.val ≤ w) (hp1 : 1 ≤ Real.log v_cyc.resPrime.val)
    (hlog_t : Real.log t_top + w + eps G ≤ (G : ℝ)) (p : P_leaf × Fin n_kit) :
    ((leafCyclePass p_fn hp_fn s_cyc he hf hu_disc y₀ x_f ht hw hl hp1 hlog_t).s p).factor =
      if p.1 = y₀ then s_cyc.factor else 1 :=
  leafPairStepAt_factor s_cyc he hf y₀ p

theorem leafCyclePass_fits {K P_leaf : Type} [Field K] [NumberField K] {n_kit G : ℕ}
    (p_fn : PUnit.{1} → P_leaf → Fin n_kit → P_leaf × Fin n_kit)
    (hp_fn : ∀ q l i, (p_fn q l i).1 = l)
    {v_cyc : FinPlace K} (s_cyc : Step v_cyc Unit)
    (he : v_cyc.e = 1) (hf : v_cyc.f = 1) (hu_disc : v_cyc.abv (discr K) = 1)
    (y₀ : P_leaf) {t_top w : ℝ} (x_f : ℝ)
    (ht : 0 < t_top) (hw : 0 < w)
    (hl : Real.log v_cyc.resPrime.val ≤ w) (hp1 : 1 ≤ Real.log v_cyc.resPrime.val)
    (hlog_t : Real.log t_top + w + eps G ≤ (G : ℝ))
    (hw_ub : w ≤ Real.log v_cyc.resPrime.val + (eps G) ^ 2) :
    let u := leafCyclePass p_fn hp_fn s_cyc he hf hu_disc y₀ x_f ht hw hl hp1 hlog_t
    FitsPeriod u.s u.tiles (eps G) := by
  dsimp only
  intro j i
  have hb := Alphabet.filler_budget (v := v_cyc) (G := G)
    (leafPairStepAt s_cyc he hf y₀) (κ := Real.exp (x_f + G)) (t := t_top) he hf
    (fun _ _ => x_f) hw hl
    (fun _ _ => by
      refine le_trans ?_ (le_mul_of_one_le_right (Real.exp_pos _).le hp1)
      apply (Real.log_le_log_iff (mul_pos ht (padded G _).hi_pos) (Real.exp_pos _)).mp
      rw [Real.log_mul ht.ne' (padded G _).hi_pos.ne', (padded_log G _).2, interval_length,
        show Real.log (interval x_f w hw).lo = x_f from Real.log_exp x_f, Real.log_exp]
      linarith only [hlog_t])
    j i hw_ub
  refine hb.trans ?_
  change _ ≤ Real.log v_cyc.resPrime.val + ((1 : ℕ) : ℝ) * (3 * eps G)
  have hsq := grid_eps_sq_le_eps G
  rw [Nat.cast_one, one_mul]
  linarith only [hsq]

theorem leafCyclePass_offers {K P_leaf : Type} [Field K] [NumberField K] {n_kit G : ℕ}
    (p_fn : PUnit.{1} → P_leaf → Fin n_kit → P_leaf × Fin n_kit)
    (hp_fn : ∀ q l i, (p_fn q l i).1 = l)
    {v_cyc : FinPlace K} (s_cyc : Step v_cyc Unit)
    (he : v_cyc.e = 1) (hf : v_cyc.f = 1) (hu_disc : v_cyc.abv (discr K) = 1)
    (y₀ : P_leaf) {t_top w : ℝ} (x_f : ℝ)
    (ht : 0 < t_top) (hw : 0 < w)
    (hl : Real.log v_cyc.resPrime.val ≤ w) (hp1 : 1 ≤ Real.log v_cyc.resPrime.val)
    (hlog_t : Real.log t_top + w + eps G ≤ (G : ℝ)) (i : Fin n_kit) :
    (leafCyclePass p_fn hp_fn s_cyc he hf hu_disc y₀ x_f ht hw hl hp1 hlog_t).offers
      (y₀, i) (s_cyc.g ()) (padded G (interval x_f w hw)) :=
  ⟨PLift.up rfl, leafPairStepAt_g s_cyc he hf y₀ (y₀, i) rfl, (0 : Fin 1), rfl⟩

theorem leafCyclePass_lo {K P_leaf : Type} [Field K] [NumberField K] {n_kit G : ℕ}
    (p_fn : PUnit.{1} → P_leaf → Fin n_kit → P_leaf × Fin n_kit)
    (hp_fn : ∀ q l i, (p_fn q l i).1 = l)
    {v_cyc : FinPlace K} (s_cyc : Step v_cyc Unit)
    (he : v_cyc.e = 1) (hf : v_cyc.f = 1) (hu_disc : v_cyc.abv (discr K) = 1)
    (y₀ : P_leaf) {t_top w : ℝ} (x_f : ℝ)
    (ht : 0 < t_top) (hw : 0 < w)
    (hl : Real.log v_cyc.resPrime.val ≤ w) (hp1 : 1 ≤ Real.log v_cyc.resPrime.val)
    (hlog_t : Real.log t_top + w + eps G ≤ (G : ℝ))
    (j : P_leaf × Fin n_kit) (i' : LeafPairIx y₀ j) (k' : Fin 1) :
    x_f - eps G ≤ Real.log
      ((leafCyclePass p_fn hp_fn s_cyc he hf hu_disc y₀ x_f ht hw hl hp1 hlog_t).tiles.B j i' k').lo := by
  change x_f - eps G ≤ Real.log (padded G (interval x_f w hw)).lo
  rw [(padded_log G (interval x_f w hw)).1,
    show Real.log (interval x_f w hw).lo = x_f from Real.log_exp x_f]

/-- Pre-placement bundle of allocations, cycle decompositions, and `mesh_grid` requests. -/
structure GridAllocBase {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym]
    [IsGalois ℚ E] {X Z M : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t_mesh : ℝ}
    {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
    (A : Arrangement hζ V U fee D_leaf) (n_coord G m₁ n_kit : ℕ)
    (C_alloc C₀ : ℝ) (D_alloc : ℕ) (T_supp : Finset (FinPlace E)) where
  e_rk : Fin (rkCard J_sym n_coord) ≃
    (GraphIndex J_sym (Coordinates n_coord J_sym) ⊕ Coordinates n_coord J_sym)
  hm₁ : NeZero m₁
  hn_kit : NeZero n_kit
  hG : 4 ≤ G
  p : Option (Fin (Fintype.card J_sym + 1)) → Nat.Primes
  a_yg : ∀ (y : Parts X Z) (g : Gal(E/ℚ)),
    Allocation E C_alloc D_alloc G (Module.finrank ℚ E) (p none) (ordinary p) (symVol A y g)
  hp_elig : ∀ s : Fin (Fintype.card J_sym + 1), Eligible E C₀ (p (some s))
  hr_ord : 0 < ordinary p 0
  hT : Real.log t_mesh ≤ ordinary p 0
  hord : ∀ s, ordinary p s ≤ (G : ℝ) / 4
  hincr : ∀ y g j,
    increment (ordinary p) (symVol A y g) j / (Module.finrank ℚ E : ℝ) ≤ (G : ℝ) / 2
  hlog_G : 1 ≤ Real.log G
  hG_quad : Real.log G ^ 2 ≤ (G : ℝ) / 2
  h_eps : eps G ≤ (G : ℝ) / 4
  h_eps10 : (eps G) ^ 2 ≤ eps G / 10
  hport : ∀ y : Parts X Z, -(G : ℝ) / 4 ≤ Real.log (portion y)
  t_top : ℝ
  ht_top : 0 < t_top
  hlog_top : Real.log t_top + eps G ≤ (G : ℝ) / 2
  hlog_cyc : ∀ y g j i, Real.log t_top + (a_yg y g).w j i + eps G ≤ (G : ℝ)
  hs_log : ∀ s : Fin (Fintype.card J_sym + 1), 1 ≤ Real.log (p (some s)).val
  ha_log : ∀ y g j i, 1 ≤ Real.log ((a_yg y g).p j i).val
  h_sup_lt : ∀ s : Fin (Fintype.card J_sym + 1), Carry.support T_supp < (p (some s)).val
  h_sup_alloc : ∀ y g j i, Carry.support T_supp < ((a_yg y g).p j i).val

section WithAllocBase

variable {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym]
  [IsGalois ℚ E] {X Z M : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t_mesh : ℝ}
  {V U : J_sym → Actual E} {fee : J_sym → ℝ}
  {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
  {A : Arrangement hζ V U fee D_leaf} {n_coord G m₁ n_kit : ℕ}
  {C_alloc C₀ : ℝ} {D_alloc : ℕ} {T_supp : Finset (FinPlace E)}
  (B : GridAllocBase A n_coord G m₁ n_kit C_alloc C₀ D_alloc T_supp)

/-- `FinPlace E` chosen for completion pass at `p (some s)`. -/
def GridAllocBase.step2Place (s : Fin (Fintype.card J_sym + 1)) : FinPlace E :=
  (cycles (B.hp_elig s) (1 : Gal(E/ℚ))).choose 1

theorem GridAllocBase.step2Place_spec (s : Fin (Fintype.card J_sym + 1)) :
    (B.step2Place s).resPrime = B.p (some s) ∧
    (B.step2Place s).abv (discr E) = 1 ∧
    (B.step2Place s).e = 1 ∧
    (B.step2Place s).f = 1 := by
  have h := (cycles (B.hp_elig s) (1 : Gal(E/ℚ))).choose_spec
  have h' := h.choose_spec.choose_spec.2.2 1
  exact ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1⟩

/-- Cycle decomposition `v_cyc`, `s_cyc`, `z_cyc` for prime `(a_yg y g).p j i` and `g`. -/
def GridAllocBase.cycData (y : Parts X Z) (g : Gal(E/ℚ))
    (j : Fin (Fintype.card J_sym)) (i : Fin ((B.a_yg y g).n j)) :
    Σ (v_c : Gal(E/ℚ) → FinPlace E) (_s_c : ∀ d, Step (v_c d) Unit), ℤ :=
  let h := cycles ((B.a_yg y g).valid j i).2.1 g
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose⟩

theorem GridAllocBase.cycData_spec (y : Parts X Z) (g : Gal(E/ℚ))
    (j : Fin (Fintype.card J_sym)) (i : Fin ((B.a_yg y g).n j)) :
    let d := B.cycData y g j i
    d.2.2.natAbs = ((B.a_yg y g).p j i).val ∧
    (∏ δ : Gal(E/ℚ), (d.2.1 δ).factor) = (d.2.2 : 𝓞 E) ∧
    ∀ δ : Gal(E/ℚ),
      (d.1 δ).resPrime = (B.a_yg y g).p j i ∧
      (d.1 δ).abv (discr E) = 1 ∧
      (d.1 δ).e = 1 ∧
      (d.1 δ).f = 1 ∧
      (d.2.1 δ).g () = g := by
  have h := (cycles ((B.a_yg y g).valid j i).2.1 g).choose_spec.choose_spec.choose_spec
  exact ⟨h.1, h.2.1, fun δ => ⟨(h.2.2 δ).1, (h.2.2 δ).2.1, (h.2.2 δ).2.2.1,
    (h.2.2 δ).2.2.2.1, (h.2.2 δ).2.2.2.2.1⟩⟩

def GridAllocBase.nLoc (y : Parts X Z) (g : Gal(E/ℚ)) (s : Fin (Fintype.card J_sym + 1)) : ℕ :=
  Fintype.card (LocalSlots (symPatterns A y g) (B.a_yg y g) s)

def GridAllocBase.zLoc (y : Parts X Z) (g : Gal(E/ℚ)) (s : Fin (Fintype.card J_sym + 1)) :
    Fin (B.nLoc y g s) ≃ LocalSlots (symPatterns A y g) (B.a_yg y g) s :=
  (Fintype.equivFin (LocalSlots (symPatterns A y g) (B.a_yg y g) s)).symm

private theorem GridAllocBase.mesh_grid_exists (y : Parts X Z) (g : Gal(E/ℚ)) :
    ∃ req : Extras (symPatterns A y g) (B.a_yg y g) → Fin (Fintype.card J_sym + 1) → ℝ,
      ∀ s t₀ t,
        Hits (ordinary B.p s) (eps G / 10) t₀ →
        (∀ r, Hits (ordinary B.p s) (eps G / 10) (t r - req r s)) →
        ∀ x y_hi, x ≤ t₀ ∧ t₀ ≤ y_hi → (∀ r, x ≤ t r ∧ t r ≤ y_hi) →
        ∀ l : Parts X Z, -(G : ℝ) / 2 + eps G ≤ Real.log (portion l) →
        have W := fun i => placed (symPatterns A y g) (B.a_yg y g) B.hr_ord
          (mesh_start A.m (symActive A y g) B.hT) s (Real.log (portion l)) t₀ t (B.zLoc y g s i)
        (∀ r : ℝ, 0 < r → ∃ (i : Fin (B.nLoc y g s)) (b : ℤ),
          ((B.step2Place s).resPrime.val : ℝ) ^ b * r ∈ padded G (W i)) ∧
        (∑ i, (padded G (W i)).len) ≤ Real.log (B.step2Place s).resPrime.val +
          (B.nLoc y g s : ℝ) * (3 * eps G) ∧
        (∀ i, x - (G : ℝ) / 2 + eps G ≤ Real.log (W i).lo ∧
          Real.log (W i).hi ≤ y_hi + (G : ℝ) / 2) ∧
        (∀ u ∈ symActive A y g s,
          ∃ i, W i = (A.m.band u).scale (portion l * Real.exp t₀)
            (mul_pos (portion_pos l) (Real.exp_pos t₀))) ∧
        B.nLoc y g s ≤ (symActive A y g s).card +
          Fintype.card (Extras (symPatterns A y g) (B.a_yg y g)) := by
  have hd_pos : 0 < Module.finrank ℚ E := Module.finrank_pos
  have h := mesh_grid A.m (symActive A y g) (B.a_yg y g) B.hr_ord B.hT B.step2Place
    (fun s => (B.step2Place_spec s).1) hd_pos (symActive_zero A y g) B.hord (B.nLoc y g) (B.zLoc y g)
  obtain ⟨req, hreq⟩ := h
  refine ⟨req, fun s t₀ t ht₀ ht x y_hi hxy ht_xy l hl => ?_⟩
  dsimp only [symPatterns] at hreq ⊢
  exact hreq s t₀ t ht₀ ht x y_hi hxy ht_xy l hl

def GridAllocBase.reqYG (y : Parts X Z) (g : Gal(E/ℚ)) :
    Extras (symPatterns A y g) (B.a_yg y g) → Fin (Fintype.card J_sym + 1) → ℝ :=
  (B.mesh_grid_exists y g).choose

theorem GridAllocBase.reqYG_spec (y : Parts X Z) (g : Gal(E/ℚ)) :
    ∀ s t₀ t,
      Hits (ordinary B.p s) (eps G / 10) t₀ →
      (∀ r, Hits (ordinary B.p s) (eps G / 10) (t r - B.reqYG y g r s)) →
      ∀ x y_hi, x ≤ t₀ ∧ t₀ ≤ y_hi → (∀ r, x ≤ t r ∧ t r ≤ y_hi) →
      ∀ l : Parts X Z, -(G : ℝ) / 2 + eps G ≤ Real.log (portion l) →
      have W := fun i => placed (symPatterns A y g) (B.a_yg y g) B.hr_ord
        (mesh_start A.m (symActive A y g) B.hT) s (Real.log (portion l)) t₀ t (B.zLoc y g s i)
      (∀ r : ℝ, 0 < r → ∃ (i : Fin (B.nLoc y g s)) (b : ℤ),
        ((B.step2Place s).resPrime.val : ℝ) ^ b * r ∈ padded G (W i)) ∧
      (∑ i, (padded G (W i)).len) ≤ Real.log (B.step2Place s).resPrime.val +
        (B.nLoc y g s : ℝ) * (3 * eps G) ∧
      (∀ i, x - (G : ℝ) / 2 + eps G ≤ Real.log (W i).lo ∧
        Real.log (W i).hi ≤ y_hi + (G : ℝ) / 2) ∧
      (∀ u ∈ symActive A y g s,
        ∃ i, W i = (A.m.band u).scale (portion l * Real.exp t₀)
          (mul_pos (portion_pos l) (Real.exp_pos t₀))) ∧
      B.nLoc y g s ≤ (symActive A y g s).card +
        Fintype.card (Extras (symPatterns A y g) (B.a_yg y g)) :=
  (B.mesh_grid_exists y g).choose_spec

/-- Filler phase request `fill` supplied to `height_grid` / `GridAtTimeWitness`. -/
def GridAllocBase.fillReq (_ : Fin G) (idx : Fin (fillerCount A B.a_yg))
    (s : Fin (Fintype.card J_sym + 1)) : ℝ :=
  match (eFiller A B.a_yg).symm idx with
  | ⟨grp, y, g, piece⟩ =>
    Fin.cases
      (fun (c : ↥(Pattern.common (symPatterns A y g)).points) =>
        B.reqYG y g (.inl c) s)
      (fun j (pr : Fin ((B.a_yg y g).n j) × Fin (Module.finrank ℚ E)) =>
        if j.val < s.val then B.reqYG y g (.inr ⟨j, pr⟩) s else 0)
      grp piece

theorem GridAllocBase.fillReq_common (r : Fin G) (y : Parts X Z) (g : Gal(E/ℚ))
    (c : ↥(Pattern.common (symPatterns A y g)).points) (s : Fin (Fintype.card J_sym + 1)) :
    B.fillReq r (commonFillerIdx A B.a_yg y g c) s = B.reqYG y g (.inl c) s := by
  unfold GridAllocBase.fillReq commonFillerIdx
  rw [Equiv.symm_apply_apply]
  rfl

theorem GridAllocBase.fillReq_run (r : Fin G) (j : Fin (Fintype.card J_sym))
    (y : Parts X Z) (g : Gal(E/ℚ))
    (i : Fin ((B.a_yg y g).n j)) (d : Fin (Module.finrank ℚ E))
    (s : Fin (Fintype.card J_sym + 1)) (h : j.val < s.val) :
    B.fillReq r (runFillerIdx A B.a_yg j y g i d) s = B.reqYG y g (.inr ⟨j, (i, d)⟩) s := by
  unfold GridAllocBase.fillReq runFillerIdx
  rw [Equiv.symm_apply_apply]
  change (if j.val < s.val then B.reqYG y g (.inr ⟨j, (i, d)⟩) s else 0) = _
  simp only [h, ↓reduceIte]

def GridAllocBase.mainReq : Fin G → Fin m₁ → Fin (Fintype.card J_sym + 1) → ℝ :=
  fun _ _ _ => 0

def GridAllocBase.fillWidth (_ : Fin G) (idx : Fin (fillerCount A B.a_yg)) : ℝ :=
  fillerWidth A B.a_yg B.hr_ord B.hT idx

theorem GridAllocBase.ordinary_pos (s : Fin (Fintype.card J_sym + 1)) :
    0 < ordinary B.p s := by
  have h1 := B.hs_log s
  change 0 < Real.log (B.p (some s)).val
  linarith

end WithAllocBase

theorem GridAllocBase.log_portion_ge {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym]
    [IsGalois ℚ E] {X Z M : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t_mesh : ℝ}
    {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D_leaf} {n_coord G m₁ n_kit : ℕ}
    {C_alloc C₀ : ℝ} {D_alloc : ℕ} {T_supp : Finset (FinPlace E)}
    (B : GridAllocBase A n_coord G m₁ n_kit C_alloc C₀ D_alloc T_supp)
    (l : Parts X Z) :
    -(G : ℝ) / 2 + eps G ≤ Real.log (portion l) := by
  linarith [B.hport l, B.h_eps]

/-- Post-placement bundle incorporating `(x_pos, s_g, J₀, Y₁)` from `GridAtTimeWitness`. -/
structure GridPassEnv {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym]
    [IsGalois ℚ E] {X Z M : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t_mesh : ℝ}
    {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D_leaf} {n_coord G m₁ n_kit : ℕ}
    {C_alloc C₀ : ℝ} {D_alloc : ℕ} {T_supp : Finset (FinPlace E)}
    (B : GridAllocBase A n_coord G m₁ n_kit C_alloc C₀ D_alloc T_supp) where
  x_pos : Fin (G * (m₁ + fillerCount A B.a_yg)) → ℝ
  s_g : Fin (G * (m₁ + fillerCount A B.a_yg)) → ℕ
  J₀ : Grid G (Fin m₁) t_mesh
  Y₁ : Fin (G * (m₁ + fillerCount A B.a_yg)) → Band
  hgap_x : ∀ u v, u < v → x_pos u + 8 * (G : ℝ) ≤ x_pos v
  hm_hits : ∀ r z s,
    Hits (ordinary B.p s) (eps G / 10)
      (x_pos (candidate G m₁ (fillerCount A B.a_yg) (r, z)))
  hf_hits : ∀ r idx s,
    Hits (ordinary B.p s) (eps G / 10)
      (x_pos (filler G m₁ (fillerCount A B.a_yg) (r, idx)) - B.fillReq r idx s)
  hJ_U : J₀.U = Finset.univ
  hJ_shift : J₀.shift = s_g ∘ candidate G m₁ (fillerCount A B.a_yg)
  hJ_band : J₀.band = Y₁ ∘ candidate G m₁ (fillerCount A B.a_yg)
  hJ_cover : J₀.cover.hi = (B.p none).val * J₀.cover.lo
  hY_bound : ∀ u, Y₁ u ≤ J₀.cover
  hY_apart : ∀ u v, u ≠ v → Disjoint (Y₁ u : Set ℝ) (Y₁ v : Set ℝ)
  hY_len : ∀ r idx,
    (Y₁ (filler G m₁ (fillerCount A B.a_yg) (r, idx))).len =
      fillerWidth A B.a_yg B.hr_ord B.hT idx
  hY_pos : ∀ u, ((B.p none).val : ℝ) ^ s_g u * (Y₁ u).lo = Real.exp (x_pos u)
  hJ_pos : ∀ u, ((B.p none).val : ℝ) ^ J₀.shift u * (J₀.band u).lo =
    Real.exp (x_pos (candidate G m₁ (fillerCount A B.a_yg) u))

section WithPassEnv

variable {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym]
  [IsGalois ℚ E] {X Z M : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t_mesh : ℝ}
  {V U : J_sym → Actual E} {fee : J_sym → ℝ}
  {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
  {A : Arrangement hζ V U fee D_leaf} {n_coord G m₁ n_kit : ℕ}
  {C_alloc C₀ : ℝ} {D_alloc : ℕ} {T_supp : Finset (FinPlace E)}
  {B : GridAllocBase A n_coord G m₁ n_kit C_alloc C₀ D_alloc T_supp}
  (P : GridPassEnv B)

@[reducible] def GridPassEnv.shiftFill (k : Fin G × Fin (fillerCount A B.a_yg)) : ℕ :=
  P.s_g (filler G m₁ (fillerCount A B.a_yg) k)

@[reducible] def GridPassEnv.bandFill (k : Fin G × Fin (fillerCount A B.a_yg)) : Band :=
  P.Y₁ (filler G m₁ (fillerCount A B.a_yg) k)

@[reducible] def GridPassEnv.tauFill (k : Fin G × Fin (fillerCount A B.a_yg)) : Gal(E/ℚ) :=
  ((eFiller A B.a_yg).symm k.2).2.2.1⁻¹

theorem GridPassEnv.bandFill_bound (k : Fin G × Fin (fillerCount A B.a_yg)) :
    P.bandFill k ≤ P.J₀.cover :=
  P.hY_bound _

theorem GridPassEnv.bandFill_sep :
    Set.univ.Pairwise fun k l =>
      Disjoint ((Sum.elim P.J₀.band P.bandFill k : Band) : Set ℝ)
        ((Sum.elim P.J₀.band P.bandFill l : Band) : Set ℝ) := by
  intro k _ l _ hkl
  rcases k with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> rcases l with ⟨l1, l2⟩ | ⟨l1, l2⟩
  · simp only [Sum.elim_inl]
    rw [P.hJ_band]
    exact P.hY_apart _ _ fun h => hkl (congrArg Sum.inl ((candidate G m₁ _).injective h))
  · simp only [Sum.elim_inl, Sum.elim_inr]
    rw [P.hJ_band]
    exact P.hY_apart _ _ fun h => by
      have hc : (candidate G m₁ (fillerCount A B.a_yg) (k1, k2)).val <
          (filler G m₁ (fillerCount A B.a_yg) (l1, l2)).val := by
        rcases lt_trichotomy k1 l1 with hlt | heq | hgt
        · exfalso
          have := earlier_row hlt (.inr l2) (.inl k2)
          rw [← filler_apply l1 l2, ← candidate_apply k1 k2, ← h] at this
          exact (Nat.lt_irrefl _) this
        · rw [heq, candidate_apply, filler_apply, index_eq, index_eq,
            finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
            Fin.val_castAdd, Fin.val_natAdd]
          exact Nat.add_lt_add_left (by omega : k2.val < m₁ + l2.val) _
        · have := earlier_row hgt (.inl k2) (.inr l2)
          rw [← filler_apply l1 l2, ← candidate_apply k1 k2] at this
          exact this
      exact ne_of_lt hc (congrArg Fin.val h)
  · simp only [Sum.elim_inr, Sum.elim_inl]
    rw [P.hJ_band]
    exact P.hY_apart _ _ fun h => by
      have hc : (filler G m₁ (fillerCount A B.a_yg) (k1, k2)).val ≠
          (candidate G m₁ (fillerCount A B.a_yg) (l1, l2)).val := by
        rcases lt_trichotomy k1 l1 with hlt | heq | hgt
        · have := earlier_row hlt (.inl l2) (.inr k2)
          rw [← filler_apply k1 k2, ← candidate_apply l1 l2] at this
          exact ne_of_gt this
        · rw [heq]
          exact ne_of_gt (before_fillers l1 l2 k2)
        · have := earlier_row hgt (.inr k2) (.inl l2)
          rw [← filler_apply k1 k2, ← candidate_apply l1 l2] at this
          exact ne_of_lt this
      exact hc (congrArg Fin.val h)
  · simp only [Sum.elim_inr]
    exact P.hY_apart _ _ fun h => hkl (congrArg Sum.inr ((filler G m₁ _).injective h))

/-- Common `p_fn` on `Parts X Z × Fin n_kit`. -/
def pairProj (E_parts : Type) (n_kit : ℕ) :
    PUnit.{1} → E_parts → Fin n_kit → (E_parts × Fin n_kit) :=
  fun _ l i => (l, i)

/-- Inner `Step 1` cycle pass parameterized cleanly by `(j', y, g, i, d)`. -/
private def GridPassEnv.step1PassOfSigma (r : Fin G) (idx : Fin (fillerCount A B.a_yg))
    (j' : Fin (Fintype.card J_sym)) (y : Parts X Z) (g : Gal(E/ℚ))
    (i : Fin ((B.a_yg y g).n j')) (d : Fin (Module.finrank ℚ E)) :
    Pass E (Parts X Z × Fin n_kit) (pairProj (Parts X Z) n_kit) B.t_top :=
  let dg := galEquiv E d
  let cd := B.cycData y g j' i
  have hsp := (B.cycData_spec y g j' i).2.2 dg
  have hv := (B.a_yg y g).valid j' i
  have hw_pos : 0 < (B.a_yg y g).w j' i :=
    lt_of_le_of_lt (by positivity) (hv.2.2.1.trans_le hv.2.2.2.1)
  have hl : Real.log (cd.1 dg).resPrime.val ≤ (B.a_yg y g).w j' i := by
    rw [hsp.1]
    exact hv.2.2.2.1
  have hp1 : 1 ≤ Real.log (cd.1 dg).resPrime.val := by
    rw [hsp.1]
    exact B.ha_log y g j' i
  let x_f := Real.log (portion y) + P.x_pos (filler G m₁ (fillerCount A B.a_yg) (r, idx))
  leafCyclePass (pairProj (Parts X Z) n_kit) (fun _ _ _ => rfl)
    (cd.2.1 dg) hsp.2.2.1 hsp.2.2.2.1 hsp.2.1 y x_f B.ht_top hw_pos hl hp1 (B.hlog_cyc y g j' i)

private def GridPassEnv.step1PassAtAux (r : Fin G) (idx : Fin (fillerCount A B.a_yg))
    (pc : FillerSigma A B.a_yg) (hpos : 0 < pc.1) :
    Pass E (Parts X Z × Fin n_kit) (pairProj (Parts X Z) n_kit) B.t_top :=
  let j' : Fin (Fintype.card J_sym) := ⟨pc.1.val - 1, by
    have hlt := pc.1.isLt; omega⟩
  have hsucc : pc.1 = j'.succ := Fin.ext (by
    change pc.1.val = (pc.1.val - 1) + 1
    have hp : 0 < pc.1.val := hpos
    omega)
  let piece : Fin ((B.a_yg pc.2.1 pc.2.2.1).n j') × Fin (Module.finrank ℚ E) :=
    cast (congrArg (fun gp => GroupPiece A B.a_yg gp pc.2.1 pc.2.2.1) hsucc) pc.2.2.2
  P.step1PassOfSigma r idx j' pc.2.1 pc.2.2.1 piece.1 piece.2

/-- Single `Step 1` cycle pass at row `r` and filler index `idx` (with `grp > 0`). -/
def GridPassEnv.step1PassAt (r : Fin G) (idx : Fin (fillerCount A B.a_yg))
    (hgrp : 0 < fillerGrp A B.a_yg idx) :
    Pass E (Parts X Z × Fin n_kit) (pairProj (Parts X Z) n_kit) B.t_top :=
  P.step1PassAtAux r idx ((eFiller A B.a_yg).symm idx) hgrp

private theorem GridPassEnv.step1PassAt_eq_ofSigma (r : Fin G) (idx : Fin (fillerCount A B.a_yg))
    (hgrp : 0 < fillerGrp A B.a_yg idx) {j_f : Fin (Fintype.card J_sym)}
    {y : Parts X Z} {g : Gal(E/ℚ)} {i : Fin ((B.a_yg y g).n j_f)} {d : Fin (Module.finrank ℚ E)}
    (heq : (eFiller A B.a_yg).symm idx = ⟨j_f.succ, y, g, (i, d)⟩) :
    P.step1PassAt r idx hgrp = P.step1PassOfSigma r idx j_f y g i d := by
  suffices h : ∀ (pc : FillerSigma A B.a_yg) (hpos : 0 < pc.1),
      pc = ⟨j_f.succ, y, g, (i, d)⟩ →
      P.step1PassAtAux r idx pc hpos = P.step1PassOfSigma r idx j_f y g i d from
    h ((eFiller A B.a_yg).symm idx) hgrp heq
  intro pc hpos hpc
  subst hpc
  rfl

private theorem GridPassEnv.step1PassOfSigma_κ (r : Fin G) (idx : Fin (fillerCount A B.a_yg))
    (j' : Fin (Fintype.card J_sym)) (y : Parts X Z) (g : Gal(E/ℚ))
    (i : Fin ((B.a_yg y g).n j')) (d : Fin (Module.finrank ℚ E)) :
    (P.step1PassOfSigma r idx j' y g i d).κ =
      Real.exp (Real.log (portion y) + P.x_pos (filler G m₁ (fillerCount A B.a_yg) (r, idx)) + G) := by
  unfold GridPassEnv.step1PassOfSigma
  exact leafCyclePass_κ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem GridPassEnv.step1PassAt_κ (r : Fin G) (idx : Fin (fillerCount A B.a_yg))
    (hgrp : 0 < fillerGrp A B.a_yg idx) :
    (P.step1PassAt r idx hgrp).κ =
      Real.exp (Real.log (portion ((eFiller A B.a_yg).symm idx).2.1) +
        P.x_pos (filler G m₁ (fillerCount A B.a_yg) (r, idx)) + G) := by
  unfold GridPassEnv.step1PassAt GridPassEnv.step1PassAtAux
  exact P.step1PassOfSigma_κ r idx _ _ _ _ _

private theorem GridPassEnv.step1PassOfSigma_lo (r : Fin G) (idx : Fin (fillerCount A B.a_yg))
    (j' : Fin (Fintype.card J_sym)) (y : Parts X Z) (g : Gal(E/ℚ))
    (i : Fin ((B.a_yg y g).n j')) (d : Fin (Module.finrank ℚ E))
    (j : Parts X Z × Fin n_kit)
    (i' : (P.step1PassOfSigma r idx j' y g i d).ix j)
    (k : Fin ((P.step1PassOfSigma r idx j' y g i d).tiles.n j i')) :
    P.x_pos (filler G m₁ (fillerCount A B.a_yg) (r, idx)) - 3 * (G : ℝ) / 4 ≤
      Real.log ((P.step1PassOfSigma r idx j' y g i d).tiles.B j i' k).lo := by
  unfold GridPassEnv.step1PassOfSigma at i' k ⊢
  have hsp := (B.cycData_spec y g j' i).2.2 (galEquiv E d)
  have hv := (B.a_yg y g).valid j' i
  have hw_pos : 0 < (B.a_yg y g).w j' i :=
    lt_of_le_of_lt (by positivity) (hv.2.2.1.trans_le hv.2.2.2.1)
  have hl : Real.log ((B.cycData y g j' i).1 (galEquiv E d)).resPrime.val ≤ (B.a_yg y g).w j' i := by
    rw [hsp.1]; exact hv.2.2.2.1
  have hp1 : 1 ≤ Real.log ((B.cycData y g j' i).1 (galEquiv E d)).resPrime.val := by
    rw [hsp.1]; exact B.ha_log y g j' i
  refine le_trans (show P.x_pos (filler G m₁ (fillerCount A B.a_yg) (r, idx)) - 3 * (G : ℝ) / 4 ≤
      (Real.log (portion y) + P.x_pos (filler G m₁ (fillerCount A B.a_yg) (r, idx))) - eps G by
    linarith [B.hport y, B.h_eps, (Nat.cast_nonneg G : (0 : ℝ) ≤ (G : ℝ))]) ?_
  exact leafCyclePass_lo (pairProj (Parts X Z) n_kit) (fun _ _ _ => rfl)
    ((B.cycData y g j' i).2.1 (galEquiv E d)) hsp.2.2.1 hsp.2.2.2.1 hsp.2.1 y
    (Real.log (portion y) + P.x_pos (filler G m₁ (fillerCount A B.a_yg) (r, idx)))
    B.ht_top hw_pos hl hp1 (B.hlog_cyc y g j' i) j i' k

private theorem GridPassEnv.step1PassAt_lo (r : Fin G) (idx : Fin (fillerCount A B.a_yg))
    (hgrp : 0 < fillerGrp A B.a_yg idx) (j : Parts X Z × Fin n_kit)
    (i' : (P.step1PassAt r idx hgrp).ix j) (k : Fin ((P.step1PassAt r idx hgrp).tiles.n j i')) :
    P.x_pos (filler G m₁ (fillerCount A B.a_yg) (r, idx)) - 3 * (G : ℝ) / 4 ≤
      Real.log ((P.step1PassAt r idx hgrp).tiles.B j i' k).lo :=
  P.step1PassOfSigma_lo r idx _ _ _ _ _ j i' k

private theorem GridPassEnv.step1PassOfSigma_fits (r : Fin G) (idx : Fin (fillerCount A B.a_yg))
    (j' : Fin (Fintype.card J_sym)) (y : Parts X Z) (g : Gal(E/ℚ))
    (i : Fin ((B.a_yg y g).n j')) (d : Fin (Module.finrank ℚ E)) :
    FitsPeriod (P.step1PassOfSigma r idx j' y g i d).s
      (P.step1PassOfSigma r idx j' y g i d).tiles (eps G) := by
  unfold GridPassEnv.step1PassOfSigma
  let dg := galEquiv E d
  let cd := B.cycData y g j' i
  have hsp := (B.cycData_spec y g j' i).2.2 dg
  have hv := (B.a_yg y g).valid j' i
  have hw_pos : 0 < (B.a_yg y g).w j' i :=
    lt_of_le_of_lt (by positivity) (hv.2.2.1.trans_le hv.2.2.2.1)
  have hl : Real.log (cd.1 dg).resPrime.val ≤ (B.a_yg y g).w j' i := by
    rw [hsp.1]; exact hv.2.2.2.1
  have hp1 : 1 ≤ Real.log (cd.1 dg).resPrime.val := by
    rw [hsp.1]; exact B.ha_log y g j' i
  refine leafCyclePass_fits (pairProj (Parts X Z) n_kit) (fun _ _ _ => rfl)
    (cd.2.1 dg) hsp.2.2.1 hsp.2.2.2.1 hsp.2.1 y
    (Real.log (portion y) + P.x_pos (filler G m₁ (fillerCount A B.a_yg) (r, idx)))
    B.ht_top hw_pos hl hp1 (B.hlog_cyc y g j' i) ?_
  rw [hsp.1]
  exact hv.2.2.2.2

private theorem GridPassEnv.step1PassAt_fits (r : Fin G) (idx : Fin (fillerCount A B.a_yg))
    (hgrp : 0 < fillerGrp A B.a_yg idx) :
    FitsPeriod (P.step1PassAt r idx hgrp).s (P.step1PassAt r idx hgrp).tiles (eps G) :=
  P.step1PassOfSigma_fits r idx _ _ _ _ _

private theorem GridPassEnv.step1PassOfSigma_resPrime (r : Fin G) (idx : Fin (fillerCount A B.a_yg))
    (j' : Fin (Fintype.card J_sym)) (y : Parts X Z) (g : Gal(E/ℚ))
    (i : Fin ((B.a_yg y g).n j')) (d : Fin (Module.finrank ℚ E)) :
    Carry.support T_supp < (P.step1PassOfSigma r idx j' y g i d).v.resPrime.val := by
  change Carry.support T_supp < ((B.cycData y g j' i).1 (galEquiv E d)).resPrime.val
  rw [((B.cycData_spec y g j' i).2.2 (galEquiv E d)).1]
  exact B.h_sup_alloc y g j' i

private theorem GridPassEnv.step1PassAt_resPrime (r : Fin G) (idx : Fin (fillerCount A B.a_yg))
    (hgrp : 0 < fillerGrp A B.a_yg idx) :
    Carry.support T_supp < (P.step1PassAt r idx hgrp).v.resPrime.val :=
  P.step1PassOfSigma_resPrime r idx _ _ _ _ _

/-- Decreasing list of `Step 1` cycle passes for row `r` and symbol `s`. -/
def GridPassEnv.step1Passes (r : Fin G) (s : Fin (Fintype.card J_sym + 1)) :
    List (Pass E (Parts X Z × Fin n_kit) (pairProj (Parts X Z) n_kit) B.t_top) :=
  ((List.finRange (fillerCount A B.a_yg)).reverse.filter
      (fun idx => decide (s < fillerGrp A B.a_yg idx))).pmap
    (fun idx (h : idx ∈ (List.finRange (fillerCount A B.a_yg)).reverse.filter
        (fun idx => decide (s < fillerGrp A B.a_yg idx))) =>
      let hlt : s < fillerGrp A B.a_yg idx := of_decide_eq_true (List.mem_filter.mp h).2
      P.step1PassAt r idx (lt_of_le_of_lt (Fin.zero_le s) hlt))
    (fun _ h => h)

/-- Wrapped extra timings `tWrapped` satisfying both `Hits` and `[x_lo, y_hi]`. -/
def GridPassEnv.tWrapped [Nonempty (Parts X Z)] (r : Fin G) (_z : Fin m₁)
    (s : Fin (Fintype.card J_sym + 1)) (y : Parts X Z) (g : Gal(E/ℚ))
    (e_ext : Extras (symPatterns A y g) (B.a_yg y g)) : ℝ :=
  match e_ext with
  | .inl c =>
    P.x_pos (filler G m₁ (fillerCount A B.a_yg) (r, commonFillerIdx A B.a_yg y g c))
  | .inr ⟨j, i, d⟩ =>
    if j.val < s.val then
      P.x_pos (filler G m₁ (fillerCount A B.a_yg) (r, runFillerIdx A B.a_yg j y g i d))
    else
      let idx₀ := maxFillerIdxLe A B.a_yg s
      let x_hi := P.x_pos (filler G m₁ (fillerCount A B.a_yg) (r, idx₀))
      let z_off := x_hi - B.fillReq r idx₀ s + B.reqYG y g (.inr ⟨j, i, d⟩) s
      let shift := (existsUnique_add_zsmul_mem_Ico (B.ordinary_pos s) z_off
        (x_hi - ordinary B.p s)).exists.choose
      z_off + (shift : ℤ) • ordinary B.p s

theorem GridPassEnv.tWrapped_eq [Nonempty (Parts X Z)] (r : Fin G) (z z' : Fin m₁)
    (s : Fin (Fintype.card J_sym + 1)) (y : Parts X Z) (g : Gal(E/ℚ))
    (e_ext : Extras (symPatterns A y g) (B.a_yg y g)) :
    P.tWrapped r z s y g e_ext = P.tWrapped r z' s y g e_ext := by
  rcases e_ext with c | ⟨j, i, d⟩ <;> simp [GridPassEnv.tWrapped]

theorem GridPassEnv.tWrapped_hits [Nonempty (Parts X Z)] (r : Fin G) (z : Fin m₁)
    (s : Fin (Fintype.card J_sym + 1)) (y : Parts X Z) (g : Gal(E/ℚ))
    (e_ext : Extras (symPatterns A y g) (B.a_yg y g)) :
    Hits (ordinary B.p s) (eps G / 10)
      (P.tWrapped r z s y g e_ext - B.reqYG y g e_ext s) := by
  rcases e_ext with c | ⟨j, i, d⟩
  · unfold GridPassEnv.tWrapped
    rw [← B.fillReq_common r y g c s]
    exact P.hf_hits r (commonFillerIdx A B.a_yg y g c) s
  · unfold GridPassEnv.tWrapped
    dsimp only
    split_ifs with h
    · rw [← B.fillReq_run r j y g i d s h]
      exact P.hf_hits r (runFillerIdx A B.a_yg j y g i d) s
    · set idx₀ := maxFillerIdxLe A B.a_yg s
      set x_hi := P.x_pos (filler G m₁ (fillerCount A B.a_yg) (r, idx₀))
      set z_off := x_hi - B.fillReq r idx₀ s + B.reqYG y g (.inr ⟨j, i, d⟩) s
      set shift := (existsUnique_add_zsmul_mem_Ico (B.ordinary_pos s) z_off
        (x_hi - ordinary B.p s)).exists.choose
      have hsub : z_off + (shift : ℤ) • ordinary B.p s - B.reqYG y g (.inr ⟨j, i, d⟩) s =
          (x_hi - B.fillReq r idx₀ s) + (shift : ℤ) * ordinary B.p s := by
        dsimp only [z_off]
        rw [zsmul_eq_mul]
        ring
      rw [hsub]
      obtain ⟨m_hit, hm_hit⟩ := P.hf_hits r idx₀ s
      refine ⟨m_hit + shift, ?_⟩
      have heq : (x_hi - B.fillReq r idx₀ s) + (shift : ℤ) * ordinary B.p s -
            ((m_hit + shift : ℤ) : ℝ) * ordinary B.p s =
          (x_hi - B.fillReq r idx₀ s) - (m_hit : ℝ) * ordinary B.p s := by
        push_cast
        ring
      rw [heq]
      exact hm_hit

theorem GridPassEnv.x_pos_mono {u v : Fin (G * (m₁ + fillerCount A B.a_yg))}
    (h : u ≤ v) : P.x_pos u ≤ P.x_pos v := by
  rcases lt_or_eq_of_le h with hlt | rfl
  · have hg := P.hgap_x u v hlt
    have hG0 : (0 : ℝ) ≤ (G : ℝ) := Nat.cast_nonneg G
    linarith
  · exact le_rfl

theorem GridPassEnv.cand_le_y_hi [Nonempty (Parts X Z)] (r : Fin G) (z : Fin m₁)
    (s : Fin (Fintype.card J_sym + 1)) :
    P.x_pos (candidate G m₁ (fillerCount A B.a_yg) (r, z)) ≤
      P.x_pos (filler G m₁ (fillerCount A B.a_yg) (r, maxFillerIdxLe A B.a_yg s)) :=
  P.x_pos_mono (before_fillers r z (maxFillerIdxLe A B.a_yg s)).le

theorem GridPassEnv.tWrapped_mem [Nonempty (Parts X Z)] (r : Fin G) (z : Fin m₁)
    (s : Fin (Fintype.card J_sym + 1)) (y : Parts X Z) (g : Gal(E/ℚ))
    (e_ext : Extras (symPatterns A y g) (B.a_yg y g)) :
    P.x_pos (candidate G m₁ (fillerCount A B.a_yg) (r, z)) ≤ P.tWrapped r z s y g e_ext ∧
      P.tWrapped r z s y g e_ext ≤
        P.x_pos (filler G m₁ (fillerCount A B.a_yg) (r, maxFillerIdxLe A B.a_yg s)) := by
  rcases e_ext with c | ⟨j, i, d⟩
  · simp only [GridPassEnv.tWrapped]
    refine ⟨P.x_pos_mono (before_fillers r z _).le, P.x_pos_mono ?_⟩
    rw [Fin.le_def, filler_apply, filler_apply, index_eq, index_eq,
      finSumFinEquiv_apply_right, finSumFinEquiv_apply_right, Fin.val_natAdd, Fin.val_natAdd]
    have hle : commonFillerIdx A B.a_yg y g c ≤ maxFillerIdxLe A B.a_yg s :=
      le_maxFillerIdxLe A B.a_yg s (by rw [fillerGrp_commonFillerIdx]; exact Fin.zero_le s)
    exact Nat.add_le_add_left (Nat.add_le_add_left hle _) _
  · dsimp only [GridPassEnv.tWrapped]
    split_ifs with h
    · refine ⟨P.x_pos_mono (before_fillers r z _).le, P.x_pos_mono ?_⟩
      rw [Fin.le_def, filler_apply, filler_apply, index_eq, index_eq,
        finSumFinEquiv_apply_right, finSumFinEquiv_apply_right, Fin.val_natAdd, Fin.val_natAdd]
      have hle : runFillerIdx A B.a_yg j y g i d ≤ maxFillerIdxLe A B.a_yg s :=
        le_maxFillerIdxLe A B.a_yg s (by
          rw [fillerGrp_runFillerIdx, Fin.le_def]
          exact h)
      exact Nat.add_le_add_left (Nat.add_le_add_left hle _) _
    · set idx₀ := maxFillerIdxLe A B.a_yg s
      set x_hi := P.x_pos (filler G m₁ (fillerCount A B.a_yg) (r, idx₀))
      set z_off := x_hi - B.fillReq r idx₀ s + B.reqYG y g (.inr ⟨j, i, d⟩) s
      have hmem := (existsUnique_add_zsmul_mem_Ico (B.ordinary_pos s) z_off
        (x_hi - ordinary B.p s)).exists.choose_spec
      change _ ≤ _ ∧ _ ≤ x_hi
      have hgap := P.hgap_x _ _ (before_fillers r z idx₀)
      have hord := B.hord s
      have hG0 : (0 : ℝ) ≤ (G : ℝ) := Nat.cast_nonneg G
      exact ⟨by linarith [hmem.1, hgap, hord, hG0], by linarith [hmem.2]⟩

private def GridPassEnv.step2D [Nonempty (Parts X Z)] (r : Fin G) (z : Fin m₁)
    (s : Fin (Fintype.card J_sym + 1)) (l : Parts X Z × Fin n_kit) (g : Gal(E/ℚ))
    (i : Fin (B.nLoc l.1 g s)) : Band :=
  let x_lo := P.x_pos (candidate G m₁ (fillerCount A B.a_yg) (r, z))
  placed (symPatterns A l.1 g) (B.a_yg l.1 g) B.hr_ord
    (mesh_start A.m (symActive A l.1 g) B.hT) s (Real.log (portion l.1))
    x_lo (P.tWrapped r z s l.1 g) (B.zLoc l.1 g s i)

private theorem GridPassEnv.step2D_spec [Nonempty (Parts X Z)] (r : Fin G) (z : Fin m₁)
    (s : Fin (Fintype.card J_sym + 1)) (l : Parts X Z × Fin n_kit) (g : Gal(E/ℚ)) :
    (∀ r_arg : ℝ, 0 < r_arg → ∃ (i : Fin (B.nLoc l.1 g s)) (b : ℤ),
      ((B.step2Place s).resPrime.val : ℝ) ^ b * r_arg ∈ padded G (P.step2D r z s l g i)) ∧
    (∑ i, (padded G (P.step2D r z s l g i)).len) ≤ Real.log (B.step2Place s).resPrime.val +
      (B.nLoc l.1 g s : ℝ) * (3 * eps G) ∧
    (∀ i, P.x_pos (candidate G m₁ (fillerCount A B.a_yg) (r, z)) - (G : ℝ) / 2 + eps G ≤
        Real.log (P.step2D r z s l g i).lo ∧
      Real.log (P.step2D r z s l g i).hi ≤
        P.x_pos (filler G m₁ (fillerCount A B.a_yg) (r, maxFillerIdxLe A B.a_yg s)) + (G : ℝ) / 2) ∧
    (∀ u ∈ symActive A l.1 g s,
      ∃ i, P.step2D r z s l g i = (A.m.band u).scale
        (portion l.1 * Real.exp (P.x_pos (candidate G m₁ (fillerCount A B.a_yg) (r, z))))
        (mul_pos (portion_pos l.1) (Real.exp_pos _))) ∧
    B.nLoc l.1 g s ≤ (symActive A l.1 g s).card +
      Fintype.card (Extras (symPatterns A l.1 g) (B.a_yg l.1 g)) :=
  B.reqYG_spec l.1 g s (P.x_pos (candidate G m₁ (fillerCount A B.a_yg) (r, z)))
    (P.tWrapped r z s l.1 g) (P.hm_hits r z s)
    (P.tWrapped_hits r z s l.1 g)
    (P.x_pos (candidate G m₁ (fillerCount A B.a_yg) (r, z)))
    (P.x_pos (filler G m₁ (fillerCount A B.a_yg) (r, maxFillerIdxLe A B.a_yg s)))
    ⟨le_rfl, P.cand_le_y_hi r z s⟩
    (P.tWrapped_mem r z s l.1 g) l.1 (B.log_portion_ge l.1)

set_option maxHeartbeats 400000 in
/-- Completion pass at row `r`, candidate `z`, and mesh symbol `s`. -/
def GridPassEnv.step2Pass [Nonempty (Parts X Z)] (r : Fin G) (z : Fin m₁)
    (s : Fin (Fintype.card J_sym + 1)) :
    Pass E (Parts X Z × Fin n_kit) (pairProj (Parts X Z) n_kit) B.t_top :=
  let hsp := B.step2Place_spec s
  have hp : 1 ≤ Real.log (B.step2Place s).resPrime.val := by
    rw [hsp.1]
    exact B.hs_log s
  phasePass (p := pairProj (Parts X Z) n_kit)
    (fun _ => fullStep hsp.2.2.1 hsp.2.2.2 (Equiv.refl _))
    hsp.2.2.1 hsp.2.2.2 hsp.2.1
    (fun _ => ((B.step2Place s).resPrime.val : 𝓞 E))
    (fun _ _ _ => rfl)
    (P.step2D r z s) (fun l g => (P.step2D_spec r z s l g).1)
    B.ht_top B.hlog_top hp
    (fun l g i => ((P.step2D_spec r z s l g).2.2.1 i).2)

theorem GridPassEnv.step2Pass_v [Nonempty (Parts X Z)] (r : Fin G) (z : Fin m₁)
    (s : Fin (Fintype.card J_sym + 1)) :
    (P.step2Pass r z s).v = B.step2Place s :=
  rfl

theorem GridPassEnv.step2Pass_κ [Nonempty (Parts X Z)] (r : Fin G) (z : Fin m₁)
    (s : Fin (Fintype.card J_sym + 1)) :
    Real.log (P.step2Pass r z s).κ =
      P.x_pos (filler G m₁ (fillerCount A B.a_yg) (r, maxFillerIdxLe A B.a_yg s)) + (G : ℝ) :=
  Real.log_exp _

theorem GridPassEnv.step2Pass_fits [Nonempty (Parts X Z)] (r : Fin G) (z : Fin m₁)
    (s : Fin (Fintype.card J_sym + 1)) :
    FitsPeriod (P.step2Pass r z s).s (P.step2Pass r z s).tiles (eps G) :=
  fun l g => (P.step2D_spec r z s l g).2.1

theorem GridPassEnv.step2Pass_lo [Nonempty (Parts X Z)] (r : Fin G) (z : Fin m₁)
    (s : Fin (Fintype.card J_sym + 1)) (j : Parts X Z × Fin n_kit)
    (i : (P.step2Pass r z s).ix j) (k : Fin ((P.step2Pass r z s).tiles.n j i)) :
    P.x_pos (candidate G m₁ (fillerCount A B.a_yg) (r, z)) - (G : ℝ) / 2 ≤
      Real.log ((P.step2Pass r z s).tiles.B j i k).lo := by
  change P.x_pos (candidate G m₁ (fillerCount A B.a_yg) (r, z)) - (G : ℝ) / 2 ≤
    Real.log (padded G (P.step2D r z s j i k)).lo
  rw [(padded_log G (P.step2D r z s j i k)).1]
  linarith [((P.step2D_spec r z s j i).2.2.1 k).1]

theorem GridPassEnv.step2Pass_offer [Nonempty (Parts X Z)] (r : Fin G) (z : Fin m₁)
    (s : Fin (Fintype.card J_sym + 1)) (l : Parts X Z × Fin n_kit) (g : Gal(E/ℚ))
    (i_loc : Fin (B.nLoc l.1 g s)) :
    (P.step2Pass r z s).offers l g (padded G (P.step2D r z s l g i_loc)) :=
  ⟨g, rfl, i_loc, rfl⟩

/-- Joint coordinate-wise pass list at row `r`, candidate `z`, and coordinate letter `v`. -/
def GridPassEnv.jointPasses [Nonempty (Parts X Z)] (r : Fin G) (z : Fin m₁)
    (v : Fin (r₄Card J_sym n_coord)) :
    List (Pass E (Parts X Z × Fin n_kit) (pairProj (Parts X Z) n_kit) B.t_top) :=
  if symOf B.e_rk v = 0 then
    P.step1Passes r 0 ++ [P.step2Pass r ⟨0, B.hm₁.pos⟩ 0]
  else
    P.step1Passes r (symOf B.e_rk v) ++ [P.step2Pass r z (symOf B.e_rk v)]

theorem GridPassEnv.jointPasses_blank_eq [Nonempty (Parts X Z)] (r : Fin G)
    (z z' : Fin m₁) {v : Fin (r₄Card J_sym n_coord)} (hv : symOf B.e_rk v = 0) :
    P.jointPasses r z v = P.jointPasses r z' v := by
  simp only [GridPassEnv.jointPasses, hv, ↓reduceIte]

theorem GridPassEnv.jointPasses_piece4_eq [Nonempty (Parts X Z)] (r : Fin G)
    (z z' : Fin m₁) (j : Fin (r₂Card J_sym n_coord)) :
    P.jointPasses r z (Fin.natAdd (r₂Card J_sym n_coord) j) =
      P.jointPasses r z' (Fin.natAdd (r₂Card J_sym n_coord) j) :=
  P.jointPasses_blank_eq r z z' (symOf_piece4 B.e_rk j)

private theorem GridPassEnv.step1PassAt_log_bounds (r : Fin G)
    (idx : Fin (fillerCount A B.a_yg)) (hgrp : 0 < fillerGrp A B.a_yg idx) :
    P.x_pos (filler G m₁ (fillerCount A B.a_yg) (r, idx)) + 3 * (G : ℝ) / 4 ≤
        Real.log (P.step1PassAt r idx hgrp).κ ∧
      Real.log (P.step1PassAt r idx hgrp).κ ≤
        P.x_pos (filler G m₁ (fillerCount A B.a_yg) (r, idx)) + (G : ℝ) := by
  rw [P.step1PassAt_κ r idx hgrp, Real.log_exp]
  have hport := B.hport ((eFiller A B.a_yg).symm idx).2.1
  have hm := mesh_portion ((eFiller A B.a_yg).symm idx).2.1
  exact ⟨by linarith, by linarith⟩

private theorem GridPassEnv.step1PassAt_inj (r : Fin G)
    {idx₁ idx₂ : Fin (fillerCount A B.a_yg)}
    {h₁ : 0 < fillerGrp A B.a_yg idx₁} {h₂ : 0 < fillerGrp A B.a_yg idx₂}
    (heq : P.step1PassAt r idx₁ h₁ = P.step1PassAt r idx₂ h₂) : idx₁ = idx₂ := by
  by_contra hne
  have hκ := congrArg (fun u => Real.log u.κ) heq
  have hb₁ := P.step1PassAt_log_bounds r idx₁ h₁
  have hb₂ := P.step1PassAt_log_bounds r idx₂ h₂
  have hG4 : (4 : ℝ) ≤ (G : ℝ) := by exact_mod_cast B.hG
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hflt : filler G m₁ (fillerCount A B.a_yg) (r, idx₁) <
        filler G m₁ (fillerCount A B.a_yg) (r, idx₂) := by
      rw [Fin.lt_def, filler_apply, filler_apply, index_eq, index_eq,
        finSumFinEquiv_apply_right, finSumFinEquiv_apply_right, Fin.val_natAdd, Fin.val_natAdd]
      exact Nat.add_lt_add_left (Nat.add_lt_add_left hlt _) _
    have hgap := P.hgap_x _ _ hflt
    linarith [hb₁.2, hb₂.1]
  · have hflt : filler G m₁ (fillerCount A B.a_yg) (r, idx₂) <
        filler G m₁ (fillerCount A B.a_yg) (r, idx₁) := by
      rw [Fin.lt_def, filler_apply, filler_apply, index_eq, index_eq,
        finSumFinEquiv_apply_right, finSumFinEquiv_apply_right, Fin.val_natAdd, Fin.val_natAdd]
      exact Nat.add_lt_add_left (Nat.add_lt_add_left hgt _) _
    have hgap := P.hgap_x _ _ hflt
    linarith [hb₁.1, hb₂.2]

private theorem GridPassEnv.step2Pass_ne_step1PassAt [Nonempty (Parts X Z)] (r : Fin G)
    (z_eff : Fin m₁) (s : Fin (Fintype.card J_sym + 1))
    {idx : Fin (fillerCount A B.a_yg)} (hlt : s < fillerGrp A B.a_yg idx)
    (hgrp : 0 < fillerGrp A B.a_yg idx) :
    P.step2Pass r z_eff s ≠ P.step1PassAt r idx hgrp := by
  intro heq
  have hκ := congrArg (fun u => Real.log u.κ) heq
  have hκ₂ := P.step2Pass_κ r z_eff s
  have hb₁ := P.step1PassAt_log_bounds r idx hgrp
  have hflt : filler G m₁ (fillerCount A B.a_yg) (r, maxFillerIdxLe A B.a_yg s) <
      filler G m₁ (fillerCount A B.a_yg) (r, idx) := by
    rw [Fin.lt_def, filler_apply, filler_apply, index_eq, index_eq,
      finSumFinEquiv_apply_right, finSumFinEquiv_apply_right, Fin.val_natAdd, Fin.val_natAdd]
    exact Nat.add_lt_add_left (Nat.add_lt_add_left (maxFillerIdxLe_lt A B.a_yg s hlt) _) _
  have hgap := P.hgap_x _ _ hflt
  have hG4 : (4 : ℝ) ≤ (G : ℝ) := by exact_mod_cast B.hG
  linarith [hb₁.1, hκ₂, hκ]

private def GridPassEnv.passPosLo [Nonempty (Parts X Z)]
    (r : Fin G) (z : Fin m₁) (v : Fin (r₄Card J_sym n_coord))
    (u : Pass E (Parts X Z × Fin n_kit) (pairProj (Parts X Z) n_kit) B.t_top) :
    Fin (G * (m₁ + fillerCount A B.a_yg)) :=
  if h : ∃ idx : Fin (fillerCount A B.a_yg),
      ∃ hlt : symOf B.e_rk v < fillerGrp A B.a_yg idx,
        u = P.step1PassAt r idx (lt_of_le_of_lt (Fin.zero_le _) hlt) then
    filler G m₁ (fillerCount A B.a_yg) (r, h.choose)
  else
    let z_eff := if symOf B.e_rk v = 0 then ⟨0, B.hm₁.pos⟩ else z
    candidate G m₁ (fillerCount A B.a_yg) (r, z_eff)

private def GridPassEnv.passPosHi [Nonempty (Parts X Z)]
    (r : Fin G) (_z : Fin m₁) (v : Fin (r₄Card J_sym n_coord))
    (u : Pass E (Parts X Z × Fin n_kit) (pairProj (Parts X Z) n_kit) B.t_top) :
    Fin (G * (m₁ + fillerCount A B.a_yg)) :=
  if h : ∃ idx : Fin (fillerCount A B.a_yg),
      ∃ hlt : symOf B.e_rk v < fillerGrp A B.a_yg idx,
        u = P.step1PassAt r idx (lt_of_le_of_lt (Fin.zero_le _) hlt) then
    filler G m₁ (fillerCount A B.a_yg) (r, h.choose)
  else
    filler G m₁ (fillerCount A B.a_yg) (r, maxFillerIdxLe A B.a_yg (symOf B.e_rk v))

private theorem GridPassEnv.passPos_step1 [Nonempty (Parts X Z)]
    (r : Fin G) (z : Fin m₁) (v : Fin (r₄Card J_sym n_coord))
    {idx : Fin (fillerCount A B.a_yg)} (hlt : symOf B.e_rk v < fillerGrp A B.a_yg idx) :
    let hgrp := lt_of_le_of_lt (Fin.zero_le _) hlt
    P.passPosLo r z v (P.step1PassAt r idx hgrp) =
        filler G m₁ (fillerCount A B.a_yg) (r, idx) ∧
      P.passPosHi r z v (P.step1PassAt r idx hgrp) =
        filler G m₁ (fillerCount A B.a_yg) (r, idx) := by
  intro hgrp
  have hex : ∃ idx' : Fin (fillerCount A B.a_yg),
      ∃ hlt' : symOf B.e_rk v < fillerGrp A B.a_yg idx',
        P.step1PassAt r idx hgrp =
          P.step1PassAt r idx' (lt_of_le_of_lt (Fin.zero_le _) hlt') :=
    ⟨idx, hlt, rfl⟩
  have heq : hex.choose = idx := by
    have hs := hex.choose_spec
    exact (P.step1PassAt_inj r hs.choose_spec).symm
  refine ⟨?_, ?_⟩
  · unfold GridPassEnv.passPosLo
    split_ifs with h'
    · exact congrArg (fun idx' => filler G m₁ (fillerCount A B.a_yg) (r, idx'))
        (P.step1PassAt_inj r h'.choose_spec.choose_spec).symm
    · exact False.elim (h' hex)
  · unfold GridPassEnv.passPosHi
    split_ifs with h'
    · exact congrArg (fun idx' => filler G m₁ (fillerCount A B.a_yg) (r, idx'))
        (P.step1PassAt_inj r h'.choose_spec.choose_spec).symm
    · exact False.elim (h' hex)

private theorem GridPassEnv.passPos_step2 [Nonempty (Parts X Z)]
    (r : Fin G) (z z_eff : Fin m₁) (v : Fin (r₄Card J_sym n_coord))
    (hz : z_eff = if symOf B.e_rk v = 0 then ⟨0, B.hm₁.pos⟩ else z) :
    P.passPosLo r z v (P.step2Pass r z_eff (symOf B.e_rk v)) =
        candidate G m₁ (fillerCount A B.a_yg) (r, z_eff) ∧
      P.passPosHi r z v (P.step2Pass r z_eff (symOf B.e_rk v)) =
        filler G m₁ (fillerCount A B.a_yg) (r, maxFillerIdxLe A B.a_yg (symOf B.e_rk v)) := by
  have hnot : ¬ ∃ idx : Fin (fillerCount A B.a_yg),
      ∃ hlt : symOf B.e_rk v < fillerGrp A B.a_yg idx,
        P.step2Pass r z_eff (symOf B.e_rk v) =
          P.step1PassAt r idx (lt_of_le_of_lt (Fin.zero_le _) hlt) := by
    rintro ⟨idx, hlt, heq⟩
    exact P.step2Pass_ne_step1PassAt r z_eff (symOf B.e_rk v) hlt
      (lt_of_le_of_lt (Fin.zero_le _) hlt) heq
  refine ⟨?_, ?_⟩
  · unfold GridPassEnv.passPosLo
    simp only [hnot, ↓reduceDIte]
    exact congrArg (fun x => candidate G m₁ (fillerCount A B.a_yg) (r, x)) hz.symm
  · unfold GridPassEnv.passPosHi
    simp only [hnot, ↓reduceDIte]

private theorem GridPassEnv.passPos_eq_row [Nonempty (Parts X Z)]
    (r : Fin G) (z : Fin m₁) (v : Fin (r₄Card J_sym n_coord))
    {u : Pass E (Parts X Z × Fin n_kit) (pairProj (Parts X Z) n_kit) B.t_top}
    (hu : u ∈ P.jointPasses r z v) :
    ∃ a b : Fin m₁ ⊕ Fin (fillerCount A B.a_yg),
      P.passPosLo r z v u = rowIndex G m₁ (fillerCount A B.a_yg) (r, a) ∧
      P.passPosHi r z v u = rowIndex G m₁ (fillerCount A B.a_yg) (r, b) := by
  unfold GridPassEnv.jointPasses at hu
  split_ifs at hu with hv0
  · rw [List.mem_append, List.mem_singleton] at hu
    rcases hu with hu1 | rfl
    · unfold GridPassEnv.step1Passes at hu1
      rw [List.mem_pmap] at hu1
      rcases hu1 with ⟨idx, hmem, rfl⟩
      have hlt : symOf B.e_rk v < fillerGrp A B.a_yg idx := by
        rw [hv0]
        exact of_decide_eq_true (List.mem_filter.mp hmem).2
      have hpos := P.passPos_step1 r z v hlt
      exact ⟨.inr idx, .inr idx, hpos.1.trans (filler_apply r idx),
        hpos.2.trans (filler_apply r idx)⟩
    · have hpos := P.passPos_step2 r z ⟨0, B.hm₁.pos⟩ v (by simp [hv0])
      rw [hv0] at hpos
      exact ⟨.inl ⟨0, B.hm₁.pos⟩, .inr (maxFillerIdxLe A B.a_yg 0),
        hpos.1.trans (candidate_apply r ⟨0, B.hm₁.pos⟩),
        hpos.2.trans (filler_apply r (maxFillerIdxLe A B.a_yg 0))⟩
  · rw [List.mem_append, List.mem_singleton] at hu
    rcases hu with hu1 | rfl
    · unfold GridPassEnv.step1Passes at hu1
      rw [List.mem_pmap] at hu1
      rcases hu1 with ⟨idx, hmem, rfl⟩
      have hlt : symOf B.e_rk v < fillerGrp A B.a_yg idx :=
        of_decide_eq_true (List.mem_filter.mp hmem).2
      have hpos := P.passPos_step1 r z v hlt
      exact ⟨.inr idx, .inr idx, hpos.1.trans (filler_apply r idx),
        hpos.2.trans (filler_apply r idx)⟩
    · have hpos := P.passPos_step2 r z z v (by simp [hv0])
      exact ⟨.inl z, .inr (maxFillerIdxLe A B.a_yg (symOf B.e_rk v)),
        hpos.1.trans (candidate_apply r z),
        hpos.2.trans (filler_apply r (maxFillerIdxLe A B.a_yg (symOf B.e_rk v)))⟩

private theorem GridPassEnv.step1Passes_pairwise (r : Fin G)
    (s : Fin (Fintype.card J_sym + 1)) :
    (P.step1Passes r s).Pairwise fun u v =>
      ∃ idx₁ idx₂ h₁ h₂, u = P.step1PassAt r idx₁ h₁ ∧ v = P.step1PassAt r idx₂ h₂ ∧
        s < fillerGrp A B.a_yg idx₁ ∧ s < fillerGrp A B.a_yg idx₂ ∧ idx₂ < idx₁ := by
  have hfin : (List.finRange (fillerCount A B.a_yg)).Pairwise (· < ·) := by
    rw [List.pairwise_iff_get]
    intro i j hij
    simpa [List.get_eq_getElem] using hij
  have hrev : (List.finRange (fillerCount A B.a_yg)).reverse.Pairwise (· > ·) :=
    List.pairwise_reverse.mpr (hfin.imp fun {_ _} h => h)
  have hfilt : ((List.finRange (fillerCount A B.a_yg)).reverse.filter
      (fun idx => decide (s < fillerGrp A B.a_yg idx))).Pairwise (· > ·) :=
    hrev.filter _
  unfold GridPassEnv.step1Passes
  rw [List.pairwise_pmap]
  exact hfilt.imp_of_mem fun {idx₁ idx₂} hm₁ hm₂ hgt h₁ h₂ =>
    let hlt₁ : s < fillerGrp A B.a_yg idx₁ := of_decide_eq_true (List.mem_filter.mp hm₁).2
    let hlt₂ : s < fillerGrp A B.a_yg idx₂ := of_decide_eq_true (List.mem_filter.mp hm₂).2
    ⟨idx₁, idx₂, lt_of_le_of_lt (Fin.zero_le _) hlt₁, lt_of_le_of_lt (Fin.zero_le _) hlt₂,
      rfl, rfl, hlt₁, hlt₂, hgt⟩

theorem GridPassEnv.jointPasses_windows [Nonempty (Parts X Z)]
    {S₀ : Parts X Z × Fin n_kit → Sector}
    (init₀ : (Fin G → Fin (r₄Card J_sym n_coord)) →
      Tape E (Parts X Z × Fin n_kit) S₀ B.t_top)
    (hzero : ∀ q, IsEmpty (init₀ q).U)
    (a : Erdos137.Calibration.Edge.History G (Fin m₁))
    (q : Fin G → Fin (r₄Card J_sym n_coord)) :
    Windows (init₀ q) (coordSeq P.jointPasses a q) G := by
  refine windows_of_pos init₀ hzero P.jointPasses P.x_pos B.hG_quad P.hgap_x
    P.passPosLo P.passPosHi ?_ ?_ ?_ ?_ ?_ a q
  · intro r z v
    unfold GridPassEnv.jointPasses
    split_ifs with hv0
    · rw [List.pairwise_append]
      refine ⟨(P.step1Passes_pairwise r 0).imp fun {u₁ u₂} h => ?_, List.pairwise_singleton _ _, ?_⟩
      · rcases h with ⟨idx₁, idx₂, h₁, h₂, rfl, rfl, hlt₁, hlt₂, hidx⟩
        have hlt₁' : symOf B.e_rk v < fillerGrp A B.a_yg idx₁ := by rw [hv0]; exact hlt₁
        have hlt₂' : symOf B.e_rk v < fillerGrp A B.a_yg idx₂ := by rw [hv0]; exact hlt₂
        rw [(P.passPos_step1 r z v hlt₂').2, (P.passPos_step1 r z v hlt₁').1,
          Fin.lt_def, filler_apply, filler_apply, index_eq, index_eq,
          finSumFinEquiv_apply_right, finSumFinEquiv_apply_right, Fin.val_natAdd, Fin.val_natAdd]
        exact Nat.add_lt_add_left (Nat.add_lt_add_left hidx _) _
      · intro u₁ hu₁ u₂ hu₂
        rw [List.mem_singleton] at hu₂
        subst hu₂
        unfold GridPassEnv.step1Passes at hu₁
        rw [List.mem_pmap] at hu₁
        rcases hu₁ with ⟨idx, hmem, rfl⟩
        have hlt : symOf B.e_rk v < fillerGrp A B.a_yg idx := by
          rw [hv0]
          exact of_decide_eq_true (List.mem_filter.mp hmem).2
        have hp1 := (P.passPos_step1 r z v hlt).1
        have hp2 := (P.passPos_step2 r z ⟨0, B.hm₁.pos⟩ v (by simp [hv0])).2
        rw [hv0] at hp2
        rw [hp1, hp2, Fin.lt_def, filler_apply, filler_apply, index_eq, index_eq,
          finSumFinEquiv_apply_right, finSumFinEquiv_apply_right, Fin.val_natAdd, Fin.val_natAdd]
        exact Nat.add_lt_add_left (Nat.add_lt_add_left (maxFillerIdxLe_lt A B.a_yg 0 (by simpa [hv0] using hlt)) _) _
    · rw [List.pairwise_append]
      refine ⟨(P.step1Passes_pairwise r (symOf B.e_rk v)).imp fun {u₁ u₂} h => ?_,
        List.pairwise_singleton _ _, ?_⟩
      · rcases h with ⟨idx₁, idx₂, h₁, h₂, rfl, rfl, hlt₁, hlt₂, hidx⟩
        rw [(P.passPos_step1 r z v hlt₂).2, (P.passPos_step1 r z v hlt₁).1,
          Fin.lt_def, filler_apply, filler_apply, index_eq, index_eq,
          finSumFinEquiv_apply_right, finSumFinEquiv_apply_right, Fin.val_natAdd, Fin.val_natAdd]
        exact Nat.add_lt_add_left (Nat.add_lt_add_left hidx _) _
      · intro u₁ hu₁ u₂ hu₂
        rw [List.mem_singleton] at hu₂
        subst hu₂
        unfold GridPassEnv.step1Passes at hu₁
        rw [List.mem_pmap] at hu₁
        rcases hu₁ with ⟨idx, hmem, rfl⟩
        have hlt : symOf B.e_rk v < fillerGrp A B.a_yg idx :=
          of_decide_eq_true (List.mem_filter.mp hmem).2
        have hp1 := (P.passPos_step1 r z v hlt).1
        have hp2 := (P.passPos_step2 r z z v (by simp [hv0])).2
        rw [hp1, hp2, Fin.lt_def, filler_apply, filler_apply, index_eq, index_eq,
          finSumFinEquiv_apply_right, finSumFinEquiv_apply_right, Fin.val_natAdd, Fin.val_natAdd]
        exact Nat.add_lt_add_left (Nat.add_lt_add_left (maxFillerIdxLe_lt A B.a_yg (symOf B.e_rk v) hlt) _) _
  · intro r s hrs z w i j u hu v hv
    obtain ⟨a_lo, _, hlo, _⟩ := P.passPos_eq_row r z i hu
    obtain ⟨_, b_hi, _, hhi⟩ := P.passPos_eq_row s w j hv
    rw [Fin.lt_def, hhi, hlo]
    exact earlier_row hrs b_hi a_lo
  · intro r z v u hu j i' k
    unfold GridPassEnv.jointPasses at hu
    split_ifs at hu with hv0
    · rw [List.mem_append, List.mem_singleton] at hu
      rcases hu with hu1 | rfl
      · unfold GridPassEnv.step1Passes at hu1
        rw [List.mem_pmap] at hu1
        rcases hu1 with ⟨idx, hmem, rfl⟩
        have hlt : symOf B.e_rk v < fillerGrp A B.a_yg idx := by
          rw [hv0]
          exact of_decide_eq_true (List.mem_filter.mp hmem).2
        rw [(P.passPos_step1 r z v hlt).1]
        exact P.step1PassAt_lo r idx _ j i' k
      · have hp := (P.passPos_step2 r z ⟨0, B.hm₁.pos⟩ v (by simp [hv0])).1
        rw [hv0] at hp
        rw [hp]
        have hstep := P.step2Pass_lo r ⟨0, B.hm₁.pos⟩ 0 j i' k
        have hG0 : (0 : ℝ) ≤ (G : ℝ) := Nat.cast_nonneg G
        linarith
    · rw [List.mem_append, List.mem_singleton] at hu
      rcases hu with hu1 | rfl
      · unfold GridPassEnv.step1Passes at hu1
        rw [List.mem_pmap] at hu1
        rcases hu1 with ⟨idx, hmem, rfl⟩
        have hlt : symOf B.e_rk v < fillerGrp A B.a_yg idx :=
          of_decide_eq_true (List.mem_filter.mp hmem).2
        rw [(P.passPos_step1 r z v hlt).1]
        exact P.step1PassAt_lo r idx _ j i' k
      · have hp := (P.passPos_step2 r z z v (by simp [hv0])).1
        rw [hp]
        have hstep := P.step2Pass_lo r z (symOf B.e_rk v) j i' k
        have hG0 : (0 : ℝ) ≤ (G : ℝ) := Nat.cast_nonneg G
        linarith
  · intro r z v u hu
    unfold GridPassEnv.jointPasses at hu
    split_ifs at hu with hv0
    · rw [List.mem_append, List.mem_singleton] at hu
      rcases hu with hu1 | rfl
      · unfold GridPassEnv.step1Passes at hu1
        rw [List.mem_pmap] at hu1
        rcases hu1 with ⟨idx, hmem, rfl⟩
        have hlt : symOf B.e_rk v < fillerGrp A B.a_yg idx := by
          rw [hv0]
          exact of_decide_eq_true (List.mem_filter.mp hmem).2
        rw [(P.passPos_step1 r z v hlt).2]
        exact (P.step1PassAt_log_bounds r idx _).2
      · have hp := (P.passPos_step2 r z ⟨0, B.hm₁.pos⟩ v (by simp [hv0])).2
        rw [hv0] at hp
        rw [hp, P.step2Pass_κ]
    · rw [List.mem_append, List.mem_singleton] at hu
      rcases hu with hu1 | rfl
      · unfold GridPassEnv.step1Passes at hu1
        rw [List.mem_pmap] at hu1
        rcases hu1 with ⟨idx, hmem, rfl⟩
        have hlt : symOf B.e_rk v < fillerGrp A B.a_yg idx :=
          of_decide_eq_true (List.mem_filter.mp hmem).2
        rw [(P.passPos_step1 r z v hlt).2]
        exact (P.step1PassAt_log_bounds r idx _).2
      · have hp := (P.passPos_step2 r z z v (by simp [hv0])).2
        rw [hp, P.step2Pass_κ]
  · intro r z v u hu
    unfold GridPassEnv.jointPasses at hu
    split_ifs at hu with hv0
    · rw [List.mem_append, List.mem_singleton] at hu
      rcases hu with hu1 | rfl
      · unfold GridPassEnv.step1Passes at hu1
        rw [List.mem_pmap] at hu1
        rcases hu1 with ⟨idx, hmem, rfl⟩
        exact P.step1PassAt_fits r idx _
      · exact P.step2Pass_fits r ⟨0, B.hm₁.pos⟩ 0
    · rw [List.mem_append, List.mem_singleton] at hu
      rcases hu with hu1 | rfl
      · unfold GridPassEnv.step1Passes at hu1
        rw [List.mem_pmap] at hu1
        rcases hu1 with ⟨idx, hmem, rfl⟩
        exact P.step1PassAt_fits r idx _
      · exact P.step2Pass_fits r z (symOf B.e_rk v)

theorem GridPassEnv.jointPasses_primes_lt [Nonempty (Parts X Z)]
    (r : Fin G) (z : Fin m₁) (v : Fin (r₄Card J_sym n_coord))
    {u : Pass E (Parts X Z × Fin n_kit) (pairProj (Parts X Z) n_kit) B.t_top}
    (hu : u ∈ P.jointPasses r z v) :
    Carry.support T_supp < u.v.resPrime.val := by
  unfold GridPassEnv.jointPasses at hu
  split_ifs at hu with hv0
  · rw [List.mem_append, List.mem_singleton] at hu
    rcases hu with hu1 | rfl
    · unfold GridPassEnv.step1Passes at hu1
      rw [List.mem_pmap] at hu1
      rcases hu1 with ⟨idx, _, rfl⟩
      exact P.step1PassAt_resPrime r idx _
    · rw [P.step2Pass_v]
      rw [(B.step2Place_spec 0).1]
      exact B.h_sup_lt 0
  · rw [List.mem_append, List.mem_singleton] at hu
    rcases hu with hu1 | rfl
    · unfold GridPassEnv.step1Passes at hu1
      rw [List.mem_pmap] at hu1
      rcases hu1 with ⟨idx, _, rfl⟩
      exact P.step1PassAt_resPrime r idx _
    · rw [P.step2Pass_v]
      rw [(B.step2Place_spec (symOf B.e_rk v)).1]
      exact B.h_sup_lt (symOf B.e_rk v)

theorem GridPassEnv.jointPasses_legal [Nonempty (Parts X Z)]
    (r : Fin G) (z : Fin m₁) (v : Fin (r₄Card J_sym n_coord)) {m : ℕ}
    (hm : ∀ q_p : Nat.Primes, Carry.support T_supp < q_p.val → Nat.Coprime q_p.val m) :
    legal (P.jointPasses r z v) m := by
  right
  change (List.map (fun (a : Pass E (Parts X Z × Fin n_kit)
      (pairProj (Parts X Z) n_kit) B.t_top) => a.v.resPrime.val) (P.jointPasses r z v)).prod.Coprime m
  have hmem : ∀ u ∈ P.jointPasses r z v, Nat.Coprime u.v.resPrime.val m :=
    fun u hu => hm u.v.resPrime (P.jointPasses_primes_lt r z v hu)
  clear hm
  generalize P.jointPasses r z v = ds at hmem ⊢
  induction ds with
  | nil => simp
  | cons u us ih =>
    rw [List.map_cons, List.prod_cons]
    exact (hmem u List.mem_cons_self).mul_left
      (ih fun w hw => hmem w (List.mem_cons_of_mem u hw))

private theorem band_ext_log_len {x y : Band}
    (hlo : Real.log x.lo = Real.log y.lo) (hlen : x.len = y.len) : x = y := by
  have hxlo : x.lo = y.lo := by
    rw [← Real.exp_log x.pos, ← Real.exp_log y.pos, hlo]
  have hxhi : Real.log x.hi = Real.log y.hi := by
    have hx : x.len = Real.log x.hi - Real.log x.lo := by
      rw [Band.len, Real.log_div x.hi_pos.ne' x.pos.ne']
    have hy : y.len = Real.log y.hi - Real.log y.lo := by
      rw [Band.len, Real.log_div y.hi_pos.ne' y.pos.ne']
    linarith
  have hyhi : x.hi = y.hi := by
    rw [← Real.exp_log x.hi_pos, ← Real.exp_log y.hi_pos, hxhi]
  exact Band.ext hxlo hyhi

def _root_.Erdos137.Scalar.Frame.Cold.Prior.Output.Tape.includesPadded
    {K ι₀ : Type} [Field K] [NumberField K]
    {S₀ : ι₀ → Sector} {t_top : ℝ} (u : Tape K ι₀ S₀ t_top)
    (j : ι₀) (g : Gal(K/ℚ)) (B : Band) : Prop :=
  u.hasMark j g B

theorem tape_includesPadded_of_fresh {K σ ι₀ P : Type} [Field K] [NumberField K] [Fintype ι₀]
    {G n b : ℕ} {S₀ : ι₀ → Sector} {t_top : ℝ} {p₀ : PUnit.{1} → P → Fin b → ι₀}
    (init₀ : (Fin G → Fin n) → Tape K ι₀ S₀ t_top)
    (passes : Fin G → σ → Fin n → List (Pass K ι₀ p₀ t_top))
    (hist : Erdos137.Calibration.Edge.History G σ) (q : Fin G → Fin n)
    {r : Fin G} {z : σ} (hhist : hist r = some z)
    {v : Pass K ι₀ p₀ t_top} (hv : v ∈ passes r z (q r))
    {j : ι₀} {g : Gal(K/ℚ)} {B : Band}
    (h : v.offers j g B) :
    (coordTape init₀ passes hist q).includesPadded j g B :=
  Tape.fresh (init₀ q) (coordSeq passes hist q) v
    (Erdos137.Calibration.Edge.Joint.in_run (fun i s => passes i s (q i)) hist r z hhist v hv G r.isLt) h

theorem GridPassEnv.jointPasses_includes_active [Nonempty (Parts X Z)]
    {S₀ : Parts X Z × Fin n_kit → Sector}
    (init₀ : (Fin G → Fin (r₄Card J_sym n_coord)) →
      Tape E (Parts X Z × Fin n_kit) S₀ B.t_top)
    (hist : Erdos137.Calibration.Edge.History G (Fin m₁))
    (q : Fin G → Fin (r₄Card J_sym n_coord))
    {r : Fin G} {z : Fin m₁} (hhist : hist r = some z)
    {j_sym : Fin (Fintype.card J_sym)} (hsym : symOf B.e_rk (q r) = j_sym.succ)
    (y : Parts X Z) (i_k : Fin n_kit) (g : Gal(E/ℚ))
    {u : ↥A.m.s} (hu : u ∈ symActive A y g j_sym.succ) :
    (coordTape init₀ P.jointPasses hist q).includesPadded (y, i_k) g
      (padded G ((A.m.band u).scale (portion y * Real.exp (P.x_pos (candidate G m₁ (fillerCount A B.a_yg) (r, z))))
        (mul_pos (portion_pos y) (Real.exp_pos _)))) := by
  have hmem : P.step2Pass r z j_sym.succ ∈ P.jointPasses r z (q r) := by
    unfold GridPassEnv.jointPasses
    rw [hsym]
    simp [Fin.succ_ne_zero]
  refine tape_includesPadded_of_fresh init₀ P.jointPasses hist q hhist hmem ?_
  obtain ⟨i_loc, hi_loc⟩ := (P.step2D_spec r z j_sym.succ (y, i_k) g).2.2.2.1 u hu
  have ho := P.step2Pass_offer r z j_sym.succ (y, i_k) g i_loc
  rwa [hi_loc] at ho

theorem GridPassEnv.jointPasses_includes_filler [Nonempty (Parts X Z)]
    {S₀ : Parts X Z × Fin n_kit → Sector}
    (init₀ : (Fin G → Fin (r₄Card J_sym n_coord)) →
      Tape E (Parts X Z × Fin n_kit) S₀ B.t_top)
    (hist : Erdos137.Calibration.Edge.History G (Fin m₁))
    (q : Fin G → Fin (r₄Card J_sym n_coord))
    {r : Fin G} {z : Fin m₁} (hhist : hist r = some z)
    (idx : Fin (fillerCount A B.a_yg)) (i_k : Fin n_kit) :
    let piece := (eFiller A B.a_yg).symm idx
    let y := piece.2.1
    let g := piece.2.2.1
    (coordTape init₀ P.jointPasses hist q).includesPadded (y, i_k) g
      (padded G ((P.bandFill (r, idx)).scale (portion y * ((B.p none).val : ℝ) ^ P.shiftFill (r, idx))
        (mul_pos (portion_pos y) (pow_pos (by exact_mod_cast (B.p none).property.pos) _)))) := by
  intro piece y g
  set s : Fin (Fintype.card J_sym + 1) := symOf B.e_rk (q r)
  set z_eff : Fin m₁ := if s = 0 then ⟨0, B.hm₁.pos⟩ else z
  by_cases hlt : s < fillerGrp A B.a_yg idx
  · have hgrp : 0 < fillerGrp A B.a_yg idx := lt_of_le_of_lt (Fin.zero_le s) hlt
    have hmem : P.step1PassAt r idx hgrp ∈ P.jointPasses r z (q r) := by
      unfold GridPassEnv.jointPasses
      split_ifs with hs0
      · rw [List.mem_append]; left
        unfold GridPassEnv.step1Passes
        rw [List.mem_pmap]
        refine ⟨idx, List.mem_filter.mpr ⟨List.mem_reverse.mpr (List.mem_finRange idx),
          decide_eq_true ?_⟩, rfl⟩
        simpa [s, hs0] using hlt
      · rw [List.mem_append]; left
        unfold GridPassEnv.step1Passes
        rw [List.mem_pmap]
        exact ⟨idx, List.mem_filter.mpr ⟨List.mem_reverse.mpr (List.mem_finRange idx),
          decide_eq_true hlt⟩, rfl⟩
    refine tape_includesPadded_of_fresh init₀ P.jointPasses hist q hhist hmem ?_
    have heq_band : (P.bandFill (r, idx)).scale
        (portion y * ((B.p none).val : ℝ) ^ P.shiftFill (r, idx))
        (mul_pos (portion_pos y) (pow_pos (by exact_mod_cast (B.p none).property.pos) _)) =
        interval (Real.log (portion y) + P.x_pos (filler G m₁ (fillerCount A B.a_yg) (r, idx)))
          (fillerWidth A B.a_yg B.hr_ord B.hT idx)
          (fillerWidth_pos A B.a_yg B.hr_ord B.hT idx) := by
      apply band_ext_log_len
      · dsimp only [GridPassEnv.bandFill, GridPassEnv.shiftFill]
        rw [Band.lo_scale, mul_assoc, P.hY_pos, Real.log_mul (portion_pos y).ne' (Real.exp_pos _).ne',
          Real.log_exp]
        exact (Real.log_exp _).symm
      · dsimp only [GridPassEnv.bandFill]
        rw [Band.len_scale, interval_length]
        exact P.hY_len r idx
    rw [heq_band]
    rcases h_e : (eFiller A B.a_yg).symm idx with ⟨⟨_ | j_f, hj⟩, y', g', pc⟩
    · exfalso; have : fillerGrp A B.a_yg idx = 0 := by simp [fillerGrp, h_e]
      omega
    · rcases pc with ⟨i_f, d_f⟩
      let j' : Fin (Fintype.card J_sym) := ⟨j_f, Nat.lt_of_succ_lt_succ hj⟩
      rw [P.step1PassAt_eq_ofSigma r idx hgrp
        (show (eFiller A B.a_yg).symm idx = ⟨j'.succ, y', g', (i_f, d_f)⟩ by rw [h_e]; rfl)]
      unfold GridPassEnv.step1PassOfSigma
      have hy' : y = y' := by dsimp only [y, piece]; rw [h_e]
      have hg' : g = g' := by dsimp only [g, piece]; rw [h_e]
      rw [hy', hg']
      have hsp := (B.cycData_spec y' g' j' i_f).2.2 (galEquiv E d_f)
      have hv := (B.a_yg y' g').valid j' i_f
      have hw_pos : 0 < (B.a_yg y' g').w j' i_f :=
        lt_of_le_of_lt (by positivity) (hv.2.2.1.trans_le hv.2.2.2.1)
      have hl : Real.log ((B.cycData y' g' j' i_f).1 (galEquiv E d_f)).resPrime.val ≤
          (B.a_yg y' g').w j' i_f := by
        rw [hsp.1]; exact hv.2.2.2.1
      have hp1 : 1 ≤ Real.log ((B.cycData y' g' j' i_f).1 (galEquiv E d_f)).resPrime.val := by
        rw [hsp.1]; exact B.ha_log y' g' j' i_f
      have hfw : fillerWidth A B.a_yg B.hr_ord B.hT idx = (B.a_yg y' g').w j' i_f := by
        unfold fillerWidth
        rw [h_e]
        rfl
      simp_rw [hfw]
      have ho := leafCyclePass_offers (pairProj (Parts X Z) n_kit) (fun _ _ _ => rfl)
        ((B.cycData y' g' j' i_f).2.1 (galEquiv E d_f)) hsp.2.2.1 hsp.2.2.2.1 hsp.2.1 y'
        (Real.log (portion y') + P.x_pos (filler G m₁ (fillerCount A B.a_yg) (r, idx)))
        B.ht_top hw_pos hl hp1 (B.hlog_cyc y' g' j' i_f) i_k
      exact Eq.mp (congrArg (fun γ =>
          (leafCyclePass (pairProj (Parts X Z) n_kit) (fun _ _ _ => rfl)
            ((B.cycData y' g' j' i_f).2.1 (galEquiv E d_f)) hsp.2.2.1 hsp.2.2.2.1 hsp.2.1 y'
            (Real.log (portion y') + P.x_pos (filler G m₁ (fillerCount A B.a_yg) (r, idx)))
            B.ht_top hw_pos hl hp1 (B.hlog_cyc y' g' j' i_f)).offers
            (y', i_k) γ _)
          hsp.2.2.2.2) ho
  · have hle : fillerGrp A B.a_yg idx ≤ s := le_of_not_gt hlt
    have hmem : P.step2Pass r z_eff s ∈ P.jointPasses r z (q r) := by
      unfold GridPassEnv.jointPasses
      split_ifs with hs0
      · rw [List.mem_append, List.mem_singleton]; right
        have hs_eq : s = 0 := hs0
        simp only [z_eff, hs_eq, ↓reduceIte]
      · rw [List.mem_append, List.mem_singleton]; right
        have hs_ne : s ≠ 0 := hs0
        simp only [z_eff, hs_ne, ↓reduceIte]
        rfl
    refine tape_includesPadded_of_fresh init₀ P.jointPasses hist q hhist hmem ?_
    rcases h_e : (eFiller A B.a_yg).symm idx with ⟨grp, y', g', pc⟩
    have hy' : y = y' := by dsimp only [y, piece]; rw [h_e]
    have hg' : g = g' := by dsimp only [g, piece]; rw [h_e]
    have hidx_eq : idx = eFiller A B.a_yg ⟨grp, y', g', pc⟩ := by
      rw [← h_e, Equiv.apply_symm_apply]
    cases grp using Fin.cases with
    | zero =>
      let c : ↥(Pattern.common (symPatterns A y' g')).points := pc
      let i_loc : Fin (B.nLoc y' g' s) := (B.zLoc y' g' s).symm (.inr (.inl c))
      have hband :
          placed (symPatterns A y' g') (B.a_yg y' g') B.hr_ord
            (mesh_start A.m (symActive A y' g') B.hT) s (Real.log (portion y'))
            (P.x_pos (candidate G m₁ (fillerCount A B.a_yg) (r, z_eff)))
            (P.tWrapped r z_eff s y' g') (B.zLoc y' g' s i_loc) =
          (P.bandFill (r, idx)).scale (portion y' * ((B.p none).val : ℝ) ^ P.shiftFill (r, idx))
            (mul_pos (portion_pos y') (pow_pos (by exact_mod_cast (B.p none).property.pos) _)) := by
        apply band_ext_log_len
        · dsimp only [GridPassEnv.bandFill, GridPassEnv.shiftFill]
          rw [placed_log, Band.lo_scale, mul_assoc, P.hY_pos,
            Real.log_mul (portion_pos y').ne' (Real.exp_pos _).ne', Real.log_exp]
          have hzi : B.zLoc y' g' s i_loc = .inr (.inl c) := Equiv.apply_symm_apply _ _
          rw [hzi]
          change Real.log (portion y') + P.tWrapped r z_eff s y' g' (.inl c) =
            Real.log (portion y') + P.x_pos (filler G m₁ (fillerCount A B.a_yg) (r, idx))
          congr 2
          change P.x_pos (filler G m₁ (fillerCount A B.a_yg) (r, commonFillerIdx A B.a_yg y' g' c)) =
            P.x_pos (filler G m₁ (fillerCount A B.a_yg) (r, idx))
          rw [commonFillerIdx, ← hidx_eq]
        · dsimp only [GridPassEnv.bandFill]
          rw [placed_len, Band.len_scale, P.hY_len r idx]
          have hzi : B.zLoc y' g' s i_loc = .inr (.inl c) := Equiv.apply_symm_apply _ _
          rw [hzi]
          change (Pattern.common (symPatterns A y' g')).width _ c =
            fillerWidth A B.a_yg B.hr_ord B.hT idx
          unfold fillerWidth
          rw [h_e]
          rfl
      rw [hy', hg']
      have ho := P.step2Pass_offer r z_eff s (y', i_k) g' i_loc
      dsimp only [GridPassEnv.step2D] at ho
      rwa [hband] at ho
    | succ j_f =>
      have hjlt : j_f.val < s.val := by
        have hg_eq : fillerGrp A B.a_yg idx = j_f.succ := by simp [fillerGrp, h_e]
        rw [hg_eq, Fin.le_def] at hle
        exact hle
      let pc' : Fin ((B.a_yg y' g').n j_f) × Fin (Module.finrank ℚ E) := pc
      let r_idx : RunIndex (B.a_yg y' g').n (Module.finrank ℚ E) s := ⟨⟨j_f.val, hjlt⟩, pc'⟩
      let i_loc : Fin (B.nLoc y' g' s) := (B.zLoc y' g' s).symm (.inr (.inr r_idx))
      have hband :
          placed (symPatterns A y' g') (B.a_yg y' g') B.hr_ord
            (mesh_start A.m (symActive A y' g') B.hT) s (Real.log (portion y'))
            (P.x_pos (candidate G m₁ (fillerCount A B.a_yg) (r, z_eff)))
            (P.tWrapped r z_eff s y' g') (B.zLoc y' g' s i_loc) =
          (P.bandFill (r, idx)).scale (portion y' * ((B.p none).val : ℝ) ^ P.shiftFill (r, idx))
            (mul_pos (portion_pos y') (pow_pos (by exact_mod_cast (B.p none).property.pos) _)) := by
        apply band_ext_log_len
        · dsimp only [GridPassEnv.bandFill, GridPassEnv.shiftFill]
          rw [placed_log, Band.lo_scale, mul_assoc, P.hY_pos,
            Real.log_mul (portion_pos y').ne' (Real.exp_pos _).ne', Real.log_exp]
          have hzi : B.zLoc y' g' s i_loc = .inr (.inr r_idx) := Equiv.apply_symm_apply _ _
          rw [hzi]
          change Real.log (portion y') + P.tWrapped r z_eff s y' g' (.inr (runMap r_idx)) =
            Real.log (portion y') + P.x_pos (filler G m₁ (fillerCount A B.a_yg) (r, idx))
          have htw : P.tWrapped r z_eff s y' g' (.inr (runMap r_idx)) =
              P.x_pos (filler G m₁ (fillerCount A B.a_yg) (r, runFillerIdx A B.a_yg j_f y' g' pc'.1 pc'.2)) := by
            have hrm : runMap r_idx = ⟨j_f, pc'⟩ := rfl
            rw [hrm]
            change (if j_f.val < s.val then
              P.x_pos (filler G m₁ (fillerCount A B.a_yg) (r, runFillerIdx A B.a_yg j_f y' g' pc'.1 pc'.2))
              else _) = _
            simp only [hjlt, ↓reduceIte]
          rw [htw]
          have hrfi : runFillerIdx A B.a_yg j_f y' g' pc'.1 pc'.2 = idx := by
            rw [hidx_eq]
            rfl
          rw [hrfi]
        · dsimp only [GridPassEnv.bandFill]
          rw [placed_len, Band.len_scale, P.hY_len r idx]
          have hzi : B.zLoc y' g' s i_loc = .inr (.inr r_idx) := Equiv.apply_symm_apply _ _
          rw [hzi]
          change (B.a_yg y' g').w j_f pc'.1 = fillerWidth A B.a_yg B.hr_ord B.hT idx
          unfold fillerWidth
          rw [h_e]
          rfl
      rw [hy', hg']
      have ho := P.step2Pass_offer r z_eff s (y', i_k) g' i_loc
      dsimp only [GridPassEnv.step2D] at ho
      rwa [hband] at ho

theorem GridPassEnv.step1PassAt_s_factor (r : Fin G) (idx : Fin (fillerCount A B.a_yg))
    (hgrp : 0 < fillerGrp A B.a_yg idx) {j_f : Fin (Fintype.card J_sym)}
    {y' : Parts X Z} {g' : Gal(E/ℚ)} {i : Fin ((B.a_yg y' g').n j_f)}
    {d : Fin (Module.finrank ℚ E)}
    (heq : (eFiller A B.a_yg).symm idx = ⟨j_f.succ, y', g', (i, d)⟩)
    (y : Parts X Z) (i_k : Fin n_kit) :
    ((P.step1PassAt r idx hgrp).s (y, i_k)).factor =
      if y = y' then ((B.cycData y' g' j_f i).2.1 (galEquiv E d)).factor else 1 := by
  rw [P.step1PassAt_eq_ofSigma r idx hgrp heq]
  unfold GridPassEnv.step1PassOfSigma
  convert leafCyclePass_s_factor (pairProj (Parts X Z) n_kit) (fun _ _ _ => rfl)
    ((B.cycData y' g' j_f i).2.1 (galEquiv E d)) _ _ _ y' _ B.ht_top _ _ _ _ (y, i_k)

theorem GridPassEnv.step1PassAt_resPrime_eq (r : Fin G) (idx : Fin (fillerCount A B.a_yg))
    (hgrp : 0 < fillerGrp A B.a_yg idx) {j_f : Fin (Fintype.card J_sym)}
    {y' : Parts X Z} {g' : Gal(E/ℚ)} {i : Fin ((B.a_yg y' g').n j_f)}
    {d : Fin (Module.finrank ℚ E)}
    (heq : (eFiller A B.a_yg).symm idx = ⟨j_f.succ, y', g', (i, d)⟩) :
    (P.step1PassAt r idx hgrp).v.resPrime = (B.a_yg y' g').p j_f i := by
  rw [P.step1PassAt_eq_ofSigma r idx hgrp heq]
  unfold GridPassEnv.step1PassOfSigma
  exact ((B.cycData_spec y' g' j_f i).2.2 (galEquiv E d)).1

theorem GridPassEnv.step1PassAt_tag_count_le [Nonempty (Parts X Z)] (r : Fin G)
    (idx : Fin (fillerCount A B.a_yg)) (hgrp : 0 < fillerGrp A B.a_yg idx) :
    (∑ j : Parts X Z × Fin n_kit, ∑ i : (P.step1PassAt r idx hgrp).ix j,
      (P.step1PassAt r idx hgrp).tiles.n j i) ≤ 3 * n_kit := by
  rcases hsym : (eFiller A B.a_yg).symm idx with ⟨grp, y', g', piece⟩
  cases grp using Fin.cases with
  | zero =>
    have h0 : fillerGrp A B.a_yg idx = 0 := by unfold fillerGrp; rw [hsym]
    omega
  | succ j_f =>
    rcases piece with ⟨i_p, d_p⟩
    rw [P.step1PassAt_eq_ofSigma r idx hgrp hsym]
    unfold GridPassEnv.step1PassOfSigma
    change (∑ j : Parts X Z × Fin n_kit, ∑ _ : LeafPairIx y' j, (1 : ℕ)) ≤ 3 * n_kit
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    calc (∑ i_k : Fin n_kit, ∑ y : Parts X Z, ∑ _ : LeafPairIx y' (y, i_k), (1 : ℕ))
        = ∑ i_k : Fin n_kit, ∑ y : Parts X Z, if y = y' then 1 else 0 := by
          refine Finset.sum_congr rfl fun i_k _ => Finset.sum_congr rfl fun y _ => ?_
          by_cases hy : y = y'
          · simp only [hy, ↓reduceIte]
            have : Unique (LeafPairIx y' (y, i_k)) :=
              ⟨⟨PLift.up hy⟩, fun _ => Subsingleton.elim _ _⟩
            simp
          · simp only [hy, ↓reduceIte]
            have : IsEmpty (LeafPairIx y' (y, i_k)) := ⟨fun q => hy q.down⟩
            simp
      _ = ∑ _i_k : Fin n_kit, 1 := by simp
      _ = n_kit := by simp
      _ ≤ 3 * n_kit := by omega

theorem GridAllocBase.sum_nLoc_le [DecidableEq J_sym] (s : Fin (Fintype.card J_sym + 1)) :
    (∑ y : Parts X Z, ∑ g : Gal(E/ℚ), B.nLoc y g s) ≤
      Fintype.card (Parts X Z) * Fintype.card (Gal(E/ℚ)) * Fintype.card A.m.s +
        fillerCount A B.a_yg := by
  have hpt : ∀ (y : Parts X Z) (g : Gal(E/ℚ)),
      B.nLoc y g s ≤
        Fintype.card A.m.s +
          (∑ grp : Fin (Fintype.card J_sym + 1), Fintype.card (GroupPiece A B.a_yg grp y g)) := by
    intro y g
    change Fintype.card (↥(symActive A y g s) ⊕
      ↥(Pattern.common (symPatterns A y g)).points ⊕
      Erdos137.PrimeSplit.RunIndex (B.a_yg y g).n (Module.finrank ℚ E) s) ≤ _
    rw [Fintype.card_sum, Fintype.card_sum]
    have hsym : Fintype.card ↥(symActive A y g s) ≤ Fintype.card A.m.s := by
      rw [Fintype.card_coe]
      exact Finset.card_le_univ _
    have hrun : Fintype.card (Erdos137.PrimeSplit.RunIndex (B.a_yg y g).n (Module.finrank ℚ E) s) ≤
        ∑ j : Fin (Fintype.card J_sym),
          Fintype.card (GroupPiece A B.a_yg j.succ y g) := by
      let f : Erdos137.PrimeSplit.RunIndex (B.a_yg y g).n (Module.finrank ℚ E) s →
          (Σ j : Fin (Fintype.card J_sym), Fin ((B.a_yg y g).n j) × Fin (Module.finrank ℚ E)) :=
        fun p => ⟨Erdos137.PrimeSplit.earlier s p.1, p.2⟩
      have hf : Function.Injective f := by
        intro p₁ p₂ h
        have h1 : Erdos137.PrimeSplit.earlier s p₁.1 = Erdos137.PrimeSplit.earlier s p₂.1 :=
          congrArg Sigma.fst h
        have hp1 : p₁.1 = p₂.1 := Fin.ext (by
          have : (Erdos137.PrimeSplit.earlier s p₁.1).val =
              (Erdos137.PrimeSplit.earlier s p₂.1).val := congrArg Fin.val h1
          simpa [Erdos137.PrimeSplit.earlier] using this)
        rcases p₁ with ⟨j₁, x₁⟩
        rcases p₂ with ⟨j₂, x₂⟩
        dsimp only at hp1
        subst hp1
        have h2 : x₁ = x₂ := by
          simpa [f] using h
        subst h2
        rfl
      calc Fintype.card (Erdos137.PrimeSplit.RunIndex (B.a_yg y g).n (Module.finrank ℚ E) s)
          ≤ Fintype.card (Σ j : Fin (Fintype.card J_sym),
              Fin ((B.a_yg y g).n j) × Fin (Module.finrank ℚ E)) :=
            Fintype.card_le_of_injective f hf
        _ = ∑ j : Fin (Fintype.card J_sym), Fintype.card (GroupPiece A B.a_yg j.succ y g) := by
            rw [Fintype.card_sigma]
            rfl
    have hsum_grp : Fintype.card ↥(Pattern.common (symPatterns A y g)).points +
        (∑ j : Fin (Fintype.card J_sym), Fintype.card (GroupPiece A B.a_yg j.succ y g)) =
        ∑ grp : Fin (Fintype.card J_sym + 1), Fintype.card (GroupPiece A B.a_yg grp y g) := by
      rw [Fin.sum_univ_succ]
      rfl
    omega
  have hsum : (∑ y : Parts X Z, ∑ g : Gal(E/ℚ), B.nLoc y g s) ≤
      Fintype.card (Parts X Z) * Fintype.card (Gal(E/ℚ)) * Fintype.card A.m.s +
        ∑ y : Parts X Z, ∑ g : Gal(E/ℚ), ∑ grp : Fin (Fintype.card J_sym + 1),
          Fintype.card (GroupPiece A B.a_yg grp y g) := by
    calc (∑ y : Parts X Z, ∑ g : Gal(E/ℚ), B.nLoc y g s)
        ≤ ∑ y : Parts X Z, ∑ g : Gal(E/ℚ), (Fintype.card A.m.s +
            ∑ grp : Fin (Fintype.card J_sym + 1), Fintype.card (GroupPiece A B.a_yg grp y g)) :=
          Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun g _ => hpt y g
      _ = (∑ y : Parts X Z, ∑ _g : Gal(E/ℚ), Fintype.card A.m.s) +
          ∑ y : Parts X Z, ∑ g : Gal(E/ℚ), ∑ grp : Fin (Fintype.card J_sym + 1),
            Fintype.card (GroupPiece A B.a_yg grp y g) := by
          simp_rw [Finset.sum_add_distrib]
      _ = _ := by
          congr 1
          simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
          ring
  have hfc : (∑ y : Parts X Z, ∑ g : Gal(E/ℚ), ∑ grp : Fin (Fintype.card J_sym + 1),
      Fintype.card (GroupPiece A B.a_yg grp y g)) = fillerCount A B.a_yg := by
    have hcard_fc : fillerCount A B.a_yg = Fintype.card (FillerSigma A B.a_yg) := by
      simpa [Fintype.card_fin] using (Fintype.card_congr (eFiller A B.a_yg)).symm
    rw [hcard_fc, Fintype.card_sigma]
    simp_rw [Fintype.card_sigma]
    rw [Finset.sum_comm (f := fun grp y => ∑ g, Fintype.card (GroupPiece A B.a_yg grp y g))]
    refine Finset.sum_congr rfl fun y _ =>
      Finset.sum_comm (f := fun g grp => Fintype.card (GroupPiece A B.a_yg grp y g))
  omega

theorem GridPassEnv.step2Pass_tag_count_le [Nonempty (Parts X Z)] [DecidableEq J_sym]
    (r : Fin G) (z : Fin m₁) (s : Fin (Fintype.card J_sym + 1)) :
    (∑ j : Parts X Z × Fin n_kit, ∑ i : (P.step2Pass r z s).ix j,
      (P.step2Pass r z s).tiles.n j i) ≤
      n_kit * ((Fintype.card (Parts X Z) * Fintype.card (Gal(E/ℚ)) * Fintype.card A.m.s +
        fillerCount A B.a_yg) * 3) := by
  unfold GridPassEnv.step2Pass
  change (∑ j : Parts X Z × Fin n_kit, ∑ i : Gal(E/ℚ), B.nLoc j.1 i s) ≤ _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  calc (∑ i_k : Fin n_kit, ∑ y : Parts X Z, ∑ g : Gal(E/ℚ), B.nLoc y g s)
      = ∑ _i_k : Fin n_kit, ∑ y : Parts X Z, ∑ g : Gal(E/ℚ), B.nLoc y g s := rfl
    _ ≤ ∑ _i_k : Fin n_kit,
          (Fintype.card (Parts X Z) * Fintype.card (Gal(E/ℚ)) * Fintype.card A.m.s +
            fillerCount A B.a_yg) * 3 :=
        Finset.sum_le_sum fun _ _ => (B.sum_nLoc_le s).trans (Nat.le_mul_of_pos_right _ (by decide))
    _ = _ := by simp

end WithPassEnv

end JointPasses

end
end Erdos137.FinalPlan

#print axioms Erdos137.FinalPlan.GridAllocBase.step2Place_spec
#print axioms Erdos137.FinalPlan.GridAllocBase.cycData_spec
#print axioms Erdos137.FinalPlan.GridAllocBase.reqYG_spec
#print axioms Erdos137.FinalPlan.GridPassEnv.tWrapped_eq
#print axioms Erdos137.FinalPlan.GridPassEnv.step2Pass_v
#print axioms Erdos137.FinalPlan.GridPassEnv.step2Pass_κ
#print axioms Erdos137.FinalPlan.GridPassEnv.step2Pass_fits
#print axioms Erdos137.FinalPlan.GridPassEnv.step2Pass_lo
#print axioms Erdos137.FinalPlan.GridPassEnv.step2Pass_offer
#print axioms Erdos137.FinalPlan.GridPassEnv.jointPasses
#print axioms Erdos137.FinalPlan.GridPassEnv.jointPasses_blank_eq
#print axioms Erdos137.FinalPlan.GridPassEnv.jointPasses_piece4_eq
#print axioms Erdos137.FinalPlan.GridPassEnv.jointPasses_windows
#print axioms Erdos137.FinalPlan.GridPassEnv.step1PassAt_s_factor
#print axioms Erdos137.FinalPlan.GridPassEnv.step1PassAt_resPrime_eq
#print axioms Erdos137.FinalPlan.GridPassEnv.step1PassAt_tag_count_le
#print axioms Erdos137.FinalPlan.GridAllocBase.sum_nLoc_le
#print axioms Erdos137.FinalPlan.GridPassEnv.step2Pass_tag_count_le
#print axioms Erdos137.FinalPlan.GridPassEnv.jointPasses_primes_lt
#print axioms Erdos137.FinalPlan.GridPassEnv.jointPasses_legal
#print axioms Erdos137.FinalPlan.tape_includesPadded_of_fresh
#print axioms Erdos137.FinalPlan.GridPassEnv.jointPasses_includes_active
#print axioms Erdos137.FinalPlan.GridPassEnv.jointPasses_includes_filler

