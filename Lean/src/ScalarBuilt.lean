import ScalarLedger

/- Keep the factorisation of the graph into its actual elementary
maps. Comparability is recorded for each separate slot and level. -/
namespace Erdos137.Scalar.Chain
open Module LinearMap
noncomputable section
variable {K V S : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {W : Type} [AddCommGroup W]

inductive Built : (A : Chain K V S) → List (A.U →ₗ[K] V) → List (A.U →ₗ[K] V) →
    List (A.U →ₗ[K] V) → List (S → Submodule K V) → List (S → Submodule K V) →
    List (S → Submodule K V) → Prop where
  | start (L : S → Submodule K V) :
      Built (Chain.start L) [LinearMap.id] [] [] [L] [] []
  | up {A : Chain K V S} {us fs gs : List (A.U →ₗ[K] V)}
      {ts xs ys : List (S → Submodule K V)}
      (p : Built A us fs gs ts xs ys) (M : S → Submodule K V)
      (pair : ∀ s, A.output s ≤ M s ∨ M s ≤ A.output s) :
      Built (A.raise M) (carry us ++ [snd K A.U V]) (carry fs) (snd K A.U V :: carry gs)
        (ts ++ [M]) xs (residue A.output (true,M) :: ys)
  | down {A : Chain K V S} {us fs gs : List (A.U →ₗ[K] V)}
      {ts xs ys : List (S → Submodule K V)}
      (p : Built A us fs gs ts xs ys) (M : S → Submodule K V)
      (pair : ∀ s, A.output s ≤ M s ∨ M s ≤ A.output s) :
      Built (A.lower M) (carry us ++ [snd K A.U V])
        (carry fs ++ [A.read.coprod (-LinearMap.id)]) (carry gs)
        (ts ++ [M]) (xs ++ [residue A.output (false,M)]) ys

def Logbook (A : Chain K V S) (L : S → Submodule K V) (G : (S → Submodule K V) → Prop)
    (cost : (S → Submodule K V) → W) (v : W) : Prop :=
  ∃ (us fs gs : List (A.U →ₗ[K] V)) (ts xs ys : List (S → Submodule K V)),
    Built A us fs gs (L :: ts) xs ys ∧
    Route A.input ⊤ ⊥ us (L :: ts) ∧ A.Device fs gs xs ys ∧
    (∀ T ∈ ts, G T) ∧ (∀ T ∈ xs ++ ys, G T) ∧
    (ts.map cost).sum - ((xs.map cost).sum + (ys.map cost).sum) = v ∧
    ∀ (e : Energy V) (x : A.U),
      work e (fs ++ A.read :: gs) x ≤ 4^(xs.length + ys.length)*work e us x



theorem logbook_start (G : (S → Submodule K V) → Prop) (L : S → Submodule K V)
    (cost : (S → Submodule K V) → W) : (start L).Logbook L G cost 0 := by
  refine ⟨[LinearMap.id],[],[],[],[],[],.start L,?_,device_start L,by simp,by simp,by simp,?_⟩
  · change Route L ⊤ ⊥ [LinearMap.id] [L]
    refine .cons _ (fun v => ⟨v,Submodule.mem_top,rfl⟩) ?_ ?_ (.nil _)
    · simp
    · intro s
      rw [top_inf_eq,Submodule.map_id]
  · intro e x
    change work e [LinearMap.id] x ≤ (4:ℝ)^(0+0)*work e [LinearMap.id] x
    simp

variable {A : Chain K V S} {L : S → Submodule K V} {G : (S → Submodule K V) → Prop}

private theorem growLogbook (x y t z : ℝ) (n : ℕ) (ht : 0 ≤ t)
    (hx : x ≤ 4*(y+t)) (hy : y ≤ 4^n*z) :
    x ≤ 4^(n+1)*(z+t) := by
  have h := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n := n)) ht
  rw [pow_succ]
  linarith

variable {cost : (S → Submodule K V) → W} {v : W}

theorem Logbook.step (h : A.Logbook L G cost v) (u : Bool × (S → Submodule K V))
    (hu : G (residue A.output u)) (hd : G u.2)
    (hh : ∀ s, A.output s ≤ u.2 s ∨ u.2 s ≤ A.output s) :
    (A.step u).Logbook L G cost
      (v + (cost u.2 - cost (residue A.output u))) := by
  obtain ⟨us,fs,gs,ts,xs,ys,hhb,hi,hc,ht,hg,hv,hn⟩ := h
  rcases u with ⟨b,M⟩
  have hts : ∀ T ∈ ts ++ [M], G T := by
    intro T hT
    simp only [List.mem_append,List.mem_singleton] at hT
    rcases hT with h|rfl
    · exact ht T h
    · exact hd
  cases b
  · refine ⟨_,_,_,_,_,_,.down hhb M hh,incoming hi M,hc.lower M,hts,?_,?_,?_⟩
    · intro T hT
      simp only [List.mem_append,List.mem_singleton] at hT
      rcases hT with (h|rfl)|h
      · exact hg T (by simp [h])
      · exact hu
      · exact hg T (by simp [h])
    · simp [List.append_eq,← hv]
      abel
    · intro e
      rintro ⟨x,y⟩
      change work e ((carry fs ++ [A.read.coprod (-LinearMap.id)]) ++
        A.read.comp (fst K A.U V) :: carry gs) (x,y) ≤
        4^((xs ++ [_]).length + ys.length) * work e (carry us ++ [snd K A.U V]) (x,y)
      rw [List.length_append,List.length_singleton,add_right_comm xs.length 1 ys.length,
        work_append e (carry us),work_carry,work_cons,work_nil,add_zero,snd_apply]
      exact growLogbook _ _ _ _ _ (e.nonneg y) (lower_norm e fs gs A.read x y) (hn e x)
  · refine ⟨_,_,_,_,_,_,.up hhb M hh,incoming hi M,hc.raise M,hts,?_,?_,?_⟩
    · intro T hT
      simp only [List.mem_append,List.mem_cons] at hT
      rcases hT with h|rfl|h
      · exact hg T (by simp [h])
      · exact hu
      · exact hg T (by simp [h])
    · simp [List.append_eq,← hv]
      abel
    · intro e
      rintro ⟨x,y⟩
      change work e (carry fs ++ (A.read.coprod LinearMap.id) :: snd K A.U V :: carry gs) (x,y) ≤
        4^(xs.length + (_ :: ys).length) * work e (carry us ++ [snd K A.U V]) (x,y)
      rw [List.length_cons,← add_assoc xs.length ys.length 1,
        work_append e (carry us),work_carry,work_cons,work_nil,add_zero,snd_apply]
      exact growLogbook _ _ _ _ _ (e.nonneg y) (raise_norm e fs gs A.read x y) (hn e x)


variable {J : Type} [DecidableEq J]

theorem Logbook.batch (h : A.Logbook L G cost v) (up : Bool) (tag : S → J) (T O : S → Submodule K V)
    (xs : List J) (hn : xs.Nodup) (hl : directed up A.output T)
    (ho : directed up O A.output)
    (hi : ∀ j, G (fun s => if tag s = j then T s else O s))
    (hg : ∀ j, G (fun s => if tag s = j then A.output s else O s)) :
    ((Erdos137.Scalar.batch up tag T O xs).foldl Chain.step A).Logbook L G cost
      (v + (xs.map fun j => cost (fun s => if tag s = j then T s else O s) -
                            cost (fun s => if tag s = j then A.output s else O s)).sum) := by
  induction xs using List.reverseRecOn with
  | nil => simpa [Erdos137.Scalar.batch] using h
  | append_singleton xs j ih =>
    have hn0 := List.nodup_append.mp hn
    have hn' : xs.Nodup ∧ j ∉ xs := ⟨hn0.1,fun h => hn0.2.2 j h j (by simp) rfl⟩
    have hp := ih hn'.1
    let u := (up,fun s => if tag s = j then T s else O s)
    have hr := batch_residue up tag T O xs hl ho j hn'.2
    have pair : ∀ s, ((Erdos137.Scalar.batch up tag T O xs).foldl Chain.step A).output s ≤ u.2 s ∨
        u.2 s ≤ ((Erdos137.Scalar.batch up tag T O xs).foldl Chain.step A).output s := by
      intro s
      rw [run,batch_eval up tag T O A.output xs hl ho s]
      by_cases hj : tag s = j
      · rw [hj,ite_eq_right hn'.2]
        change A.output s ≤ (if tag s = j then T s else O s) ∨
          (if tag s = j then T s else O s) ≤ A.output s
        rw [ite_eq_left hj]
        cases up
        · exact Or.inr (hl s)
        · exact Or.inl (hl s)
      · unfold u
        dsimp only
        rw [ite_eq_right hj]
        split
        · cases up
          · exact Or.inl ((hl s).trans (ho s))
          · exact Or.inr ((ho s).trans (hl s))
        · cases up
          · exact Or.inl (ho s)
          · exact Or.inr (ho s)
    have hs := hp.step u (by unfold u; rw [hr]; exact hg j) (hi j) pair
    unfold u at hs
    rw [hr] at hs
    simp only [Erdos137.Scalar.batch,List.map_append,List.foldl_append,
      List.sum_append,List.map_singleton,List.sum_singleton,← add_assoc]
    exact hs
end
end Erdos137.Scalar.Chain
