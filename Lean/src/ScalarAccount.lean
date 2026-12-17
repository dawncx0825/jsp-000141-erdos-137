import ScalarCounted

namespace Erdos137.Scalar.Sink.Envelope
open Module Submodule Setting Finset
noncomputable section
variable {K S C J X E : Type} [Field K] [DecidableEq J] [Fintype J]
  {P : Chart S C J X} {B : Setting K S J} (H : Envelope P B)

theorem account (r w : ℕ) (Z : ℕ) (hZ : ∀ c, 4*(r*w)*H.t c ≤ Z) :
    let N := r*w
    let M := H.complete r w
    ∃ (us vs : List (M.U →ₗ[K] Space K N)) (ts xs ys : List (S × ℕ → Submodule K (Space K N))),
      Route M.input ⊤ ⊥ us ts ∧
      Route M.input ⊤ ⊥ vs (xs ++ B.levels N N N :: ys) ∧
      (∀ T ∈ ts, Supply P N Z T) ∧ (∀ T ∈ xs ++ ys, Supply P N Z T) ∧
      ts.length = 1 + r*(2*Fintype.card J) ∧ xs.length + ys.length = r*(2*Fintype.card J) ∧
      ((ts.map prodCost).sum - ((xs ++ ys).map prodCost).sum =
        prodCost (B.levels N 0 0) + (fun s z => H.cost s z r w)) ∧
      ∀ (e : Energy (Space K N)) (x : M.U),
        Chain.work e vs x ≤ 4^(r*(2*Fintype.card J))*Chain.work e us x := by
  intro N M
  have h := H.paid r w Z hZ
  obtain ⟨us,fs,gs,ts,xs,ys,hi,hd,ht,hg,hv,hn⟩ := h
  have hp := hd.route
  rw [H.complete_output] at hp
  have hf (ls : List (S × ℕ → Submodule K (Space K N))) (hl : Path M.input ⊤ ⊥ ls) :
      ls.length = 1 + r*(2*Fintype.card J) := by
    have hh := hl.length
    rw [finrank_bot,add_zero,finrank_top] at hh
    have hd' : finrank K (Space K N) = 2*(r*w)+1 := by simp [Space,N]
    rw [hd',show finrank K M.U = _ from H.complete_degree r w] at hh
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) hh
  have hlen := hf _ hp.path
  rw [List.length_append,List.length_cons] at hlen
  have hl : xs.length + ys.length = r*(2*Fintype.card J) := by omega
  rw [hl] at hn
  refine ⟨_,_,_,_,_,hi,hp,?_,hg,hf _ hi.path,hl,?_,hn⟩
  · intro T hT
    rcases List.mem_cons.mp hT with rfl|h
    · exact H.initial N Z hZ
    · exact ht _ h
  · rw [List.map_cons,List.sum_cons,List.map_append,List.sum_append,add_sub_assoc,hv]


omit [DecidableEq J] [Fintype J] in
theorem start_cost (B : Setting K S J) (N : ℕ) (s z : S) :
    prodCost (B.levels N 0 0) s z = ((2:ℝ)*N+1) * (2*N*B.t s) * (2*N*B.t z) := by
  have he (s : S) : ranks (B.levels N 0 0) s = clipped N (B.t s) (B.a s) 0 0 :=
    ranks_eq (B.levels N 0 0) s (B.A (B.tag s)) (B.det (B.tag s))
      (clipped N (B.t s) (B.a s) 0 0) (clipped_monotone ..) (fun _ => rfl)
  simp [prodCost,he,clipped]
  ring

variable [Fintype S] [Fintype E] (left right : E → S) (diag : S → ℝ)
    (κ : E → ℝ) (hk : ∀ e, 0 ≤ κ e)

def arch (B : Setting K S J) : Arch S E where
  l := left
  z := right
  same e := decide (B.tag (left e) = B.tag (right e))
  diag := diag
  κ := κ
  hk := hk
  t s := B.t s
  a s := B.a s
  ha _ := Nat.cast_nonneg _

def bill (d : S → S → ℝ) :=
  (∑ s, diag s*d s s) - ∑ e, κ e*d (left e) (right e)

theorem total_bill (r w : ℕ) (hr : 0 < r)
    (hs : ∀ e, H.use (B.tag (left e)) = H.use (B.tag (right e))) :
    let G := arch left right diag κ hk B
    let n := 2*(r*w)
    bill left right diag κ (prodCost (B.levels (r*w) 0 0) + (fun s z => H.cost s z r w)) ≤
      G.target n + (G.mass/(4*(r:ℝ)^2))*index n := by
  intro G n
  refine le_trans (le_of_eq ?_) (G.budget r w hr)
  have h1 (s : S) : H.cost s s r w =
      auxNet true (2*(r:ℝ)*w*B.t s) (B.a s) (2*(r:ℝ)*w*B.t s) (B.a s) r w := by
    simpa using H.cost_eq s s rfl r w
  have h2 (e : E) := H.cost_eq _ _ (hs e) r w
  simp only [bill,Pi.add_apply,start_cost,h1,h2,G,Arch.traceForm,Arch.exchange,arch,
    Nat.cast_mul,Nat.cast_ofNat,mul_add,sum_add_distrib,mul_sub,mul_sum]
  rw [add_sub_add_comm]
  congr 1
  congr 1 <;> exact sum_congr rfl (fun _ _ => by ring)

end
end Erdos137.Scalar.Sink.Envelope
