import UpTensorJoinPhysical
namespace Erdos137.Scalar.Frame.Cold.Prior.Output
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Shadow Alphabet
open Erdos137.Up Real
open scoped Classical BigOperators
noncomputable section
variable {K ι Q P : Type} [Field K] [NumberField K]
  {S : ι → Sector} {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι}

/-- Split each enlarged interval at its two unpadded endpoints. -/
def slice3 (G : ℕ) (D : Band) (j : Fin 3) : Band :=
  if j = 0 then (Calendar.pad G).left D else if j = 1 then D else (Calendar.pad G).right D

theorem slice3_all (G : ℕ) (D B : Band) :
    (∃ j, slice3 G D j = B) ↔
      B = (Calendar.pad G).left D ∨ B = D ∨ B = (Calendar.pad G).right D := by
  constructor
  · rintro ⟨j,rfl⟩
    unfold slice3
    split
    · exact .inl rfl
    split
    · exact .inr (.inl rfl)
    exact .inr (.inr rfl)
  rintro (rfl|rfl|rfl)
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  exact ⟨2,rfl⟩

theorem slice3_cover (G : ℕ) (D : Band) (x : ℝ) :
    (∃ j, x ∈ slice3 G D j) ↔ x ∈ padded G D := by
  rw [show x ∈ padded G D ↔
      x ∈ (Calendar.pad G).left D ∨ x ∈ D ∨ x ∈ (Calendar.pad G).right D from
    ((Calendar.pad G).coverage D x).symm]
  constructor
  · rintro ⟨j,hj⟩
    rcases (slice3_all G D _).mp ⟨j,rfl⟩ with h|h|h
    · exact .inl (h ▸ hj)
    · exact .inr (.inl (h ▸ hj))
    exact .inr (.inr (h ▸ hj))
  rintro (h|h|h)
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  exact ⟨2,h⟩

theorem slice3_le (G : ℕ) (D : Band) (j : Fin 3) : slice3 G D j ≤ padded G D :=
  fun _ hx => (slice3_cover G D _).mp ⟨j,hx⟩

theorem slice3_len (G : ℕ) (D : Band) :
    (∑ j, (slice3 G D j).len) = (padded G D).len := by
  rw [Fin.sum_univ_three,padded_len]
  change ((Calendar.pad G).left D).len + D.len + ((Calendar.pad G).right D).len = _
  rw [((Calendar.pad G).lengths D).1,((Calendar.pad G).lengths D).2,Calendar.pad]
  simp only [log_exp,neg_neg]
  ring

variable (a : Pass K ι p t)
def Pass.offers (j : ι) (g : Gal(K/ℚ)) (D : Band) :=
  ∃ i : a.ix j, (a.s j).g i = g ∧ ∃ k, a.tiles.B j i k = D

variable (G : ℕ) (D : (j : ι) → (i : a.ix j) → Fin (a.tiles.n j i) → Band)
    (hD : ∀ j i k, a.tiles.B j i k = padded G (D j i k))
    (ht : 0 ≤ t)

def Pass.splice : Pass K ι p t where
  v := a.v
  ix := a.ix
  s := a.s
  κ := a.κ
  pos := a.pos
  unit := a.unit
  m := a.m
  common := a.common
  tiles :=
    { e := a.tiles.e
      f := a.tiles.f
      n := fun j i => a.tiles.n j i * 3
      B := fun j i k => slice3 G (D j i (finProdFinEquiv.symm k).1)
        (finProdFinEquiv.symm k).2
      cover := by
        intro j i r hr
        obtain ⟨k,m,h⟩ := a.tiles.cover j i r hr
        rw [hD,← slice3_cover] at h
        obtain ⟨z,hz⟩ := h
        refine ⟨finProdFinEquiv (k,z),m,?_⟩
        simpa only [Equiv.symm_apply_apply] using hz
      low := by
        intro j i k
        have h := a.tiles.low j i (finProdFinEquiv.symm k).1
        rw [hD] at h
        exact le_trans (mul_le_mul_of_nonneg_left (Band.le_iff.mp (slice3_le G _ _)).2 ht) h }

local notation "a₁" => a.splice G D hD ht

theorem Pass.splice_offers (j : ι) (i : a.ix j) (k : Fin (a.tiles.n j i)) (z : Fin 3) :
    (a₁).offers j ((a.s j).g i) (slice3 G (D j i k) z) := by
  refine ⟨i,rfl,finProdFinEquiv (k,z),?_⟩
  simp only [Pass.splice,Equiv.symm_apply_apply]

theorem Pass.splice_sum (j : ι) (i : a.ix j) :
    (∑ k, ((a₁).tiles.B j i k).len) = ∑ k, (a.tiles.B j i k).len := by
  change (∑ k : Fin (a.tiles.n j i * 3),
    (slice3 G (D j i (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2).len) = _
  rw [← Equiv.sum_comp (finProdFinEquiv (m:=a.tiles.n j i) (n:=3)),Fintype.sum_prod_type]
  simp only [Pass.splice,Equiv.symm_apply_apply,slice3_len,hD]

theorem Pass.splice_fits {δ : ℝ} (hδ : 0 ≤ δ) (h : FitsPeriod a.s a.tiles δ) :
    FitsPeriod (a₁).s (a₁).tiles δ := by
  intro j i
  refine le_trans (a.splice_sum G D hD ht j i).le ?_
  change _ ≤ log a.v.resPrime.val + ((a.tiles.n j i * 3:ℕ):ℝ) * (3*δ)
  refine (h j i).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (by positivity)))
  change (a.tiles.n j i : ℝ) ≤ ((a.tiles.n j i * 3:ℕ):ℝ)
  exact_mod_cast Nat.le_mul_of_pos_right _ (by decide : 0 < 3)

theorem Pass.splice_count [Fintype ι] :
    (∑ j, ∑ i, (a₁).tiles.n j i) = (∑ j, ∑ i, a.tiles.n j i)*3 := by
  change (∑ j, ∑ i, a.tiles.n j i * 3) = _
  simp only [Finset.sum_mul]

end
end Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Scalar.Frame.Cold.Prior.Output
#print axioms Pass.splice_offers
#print axioms Pass.splice_fits
#print axioms Pass.splice_count
