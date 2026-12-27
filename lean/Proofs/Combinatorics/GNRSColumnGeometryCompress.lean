import Proofs.Combinatorics.GNRSColumnRootedClusters

/-!
# Minor lifting with isolated labels

Graph reductions keep the ambient vertex type fixed. A removed vertex
is isolated, so its corresponding branch may be empty. Every branch
of a forbidden model touches another branch. This ensures nonemptiness
after expansion and permits the usual composition argument.
-/

namespace GNRS.Column
open SimpleGraph Problem Trace

variable {V I : Type*} {G H : SimpleGraph V} {F : SimpleGraph I}
  {S U : Set V} {x y : V}

/-- A minor model permitting isolated labels to have empty branches. -/
structure Compression (G H : SimpleGraph V) (part : V → Set V) : Prop where
  conn : ∀ i, (G.induce (part i)).Preconnected
  apart : ∀ i j, i ≠ j → Disjoint (part i) (part j)
  join : ∀ i j, H.Adj i j → Touches G (part i) (part j)

namespace Compression
variable {part : V → Set V} (P : Compression G H part)

/-- Union of the original pieces of the labels in one branch. -/
def expand (part : V → Set V) (S : Set V) := {x | ∃ i ∈ S, x ∈ part i}

lemma contain {i : V} (hi : i ∈ S) : part i ⊆ expand part S :=
  fun _ h => ⟨i,hi,h⟩

include P

lemma disjoint (dis : Disjoint S U) : Disjoint (expand part S) (expand part U) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨i,hi,xh⟩ ⟨j,hj,yh⟩
  exact Set.disjoint_left.mp
    (P.apart i j fun e => Set.disjoint_left.mp dis (e ▸ hi) hj) xh yh

lemma touches (e : Touches H S U) : Touches G (expand part S) (expand part U) := by
  obtain ⟨i,hi,j,hj,h⟩ := e
  obtain ⟨a,ha,b,hb,edge⟩ := P.join i j h
  exact ⟨a,contain hi ha,b,contain hj hb,edge⟩

/-- Traverse an expanded walk, using one chosen contact for each
step and paths inside the pieces between successive contacts. -/
lemma lift {i j : S} (p : (H.induce S).Walk i j) (x y : expand part S)
    (hx : x.val ∈ part i.val) (hy : y.val ∈ part j.val) :
    (G.induce (expand part S)).Reachable x y := by
  induction p generalizing x with
  | @nil i => exact (P.conn _ ⟨_,hx⟩ ⟨_,hy⟩).map (G.induceHomOfLE (contain i.property)).toHom
  | @cons i j k e _ ih =>
    obtain ⟨a,ha,b,hb,edge⟩ := P.join i.val j.val e
    let u : expand part S := ⟨a,contain i.property ha⟩
    let v : expand part S := ⟨b,contain j.property hb⟩
    have h₁ : (G.induce (expand part S)).Reachable x u :=
      (P.conn _ ⟨_,hx⟩ ⟨_,ha⟩).map (G.induceHomOfLE (contain i.property)).toHom
    have h₂ : (G.induce (expand part S)).Adj u v := edge
    exact (h₁.trans h₂.reachable).trans (ih v hb hy)

/-- Every label of the forbidden graph has a neighbor, hence each
expanded branch has a witness even if isolated labels were discarded. -/
theorem minor (active : ∀ i, ∃ j, F.Adj i j) (m : Minor F H) : Minor F G := by
  obtain ⟨B,conn,dis,hit⟩ := m
  refine ⟨fun i => expand part (B i),?_,fun i j ne => P.disjoint (dis i j ne),
    fun i j e => P.touches (hit i j e)⟩
  intro i
  obtain ⟨j,e⟩ := active i
  obtain ⟨x,hx,_⟩ := P.touches (hit i j e)
  refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨x,hx⟩,?_⟩
  rintro ⟨y,b,hb,hy⟩
  obtain ⟨a,ha,hx⟩ := hx
  obtain ⟨p⟩ := (conn i).preconnected ⟨a,ha⟩ ⟨b,hb⟩
  exact P.lift p _ _ hx hy

theorem excluded (ex : TwoExcluded G) : TwoExcluded H := by
  constructor
  · apply mt (P.minor ?_) ex.1
    intro i
    by_cases h : i = 0
    · subst i
      exact ⟨1,by simp⟩
    exact ⟨0,by simpa using h⟩
  · apply mt (P.minor ?_) ex.2
    rintro (i|j)
    · exact ⟨.inr 0,by simp⟩
    · exact ⟨.inl 0,by simp⟩

end Compression

/-- The two exclusions are inherited when edges are omitted. -/
lemma excluded_subgraph (ex : TwoExcluded G) (sub : H ≤ G) : TwoExcluded H := by
  have P : Compression G H (fun i => {i}) := by
    refine ⟨fun i => (induce_one G i).preconnected,?_,fun i j e => ⟨i,rfl,j,rfl,sub e⟩⟩
    intro i j ne
    simpa using ne
  exact P.excluded ex

/-- Replace a label x by a connected set W containing x, with all
other retained labels outside W. Covers both contracting a single
edge and adding the virtual boundary edge of a small separator. -/
lemma excluded_absorb (ex : TwoExcluded G) (S W : Set V) (x : V)
    (hx : x ∈ W) (conn : (G.induce W).Connected) (meet : ∀ i ∈ S, i ∈ W → i = x)
    (full : ∀ ⦃i j⦄, H.Adj i j → i ∈ S)
    (edges : ∀ ⦃i j⦄, H.Adj i j → G.Adj i j ∨
      (i = x ∧ ∃ w ∈ W, G.Adj w j) ∨ (j = x ∧ ∃ w ∈ W, G.Adj w i)) :
    TwoExcluded H := by
  classical
  let B (i : V) := if i = x then W else if i ∈ S then {i} else ∅
  have self (i : V) (hi : i ∈ S) : i ∈ B i := by
    by_cases h : i = x
    · subst i
      simp [B,hx]
    simp [B,h,hi]
  have uniq (i j : V) (hj : j ∈ S) (mem : j ∈ B i) : j = i := by
    unfold B at mem
    split at mem
    · rename_i eq
      exact (meet j hj mem).trans eq.symm
    split at mem
    · exact mem
    · exact mem.elim
  have P : Compression G H B := by
    refine ⟨?_,?_,?_⟩
    · intro i
      by_cases h : i = x
      · exact (congrArg (fun Q => (G.induce Q).Preconnected)
          (show B i = W by simp [B,h])).mpr conn.preconnected
      by_cases hi : i ∈ S
      · exact (congrArg (fun Q => (G.induce Q).Preconnected)
          (show B i = {i} by simp [B,h,hi])).mpr (induce_one G i).preconnected
      intro u
      have hu := u.property
      simp [B,h,hi] at hu
    · intro i j ne
      refine Set.disjoint_left.mpr fun z hi hj => ?_
      by_cases hz : z ∈ S
      · exact ne ((uniq i z hz hi).symm.trans (uniq j z hz hj))
      have eq (k : V) (h : z ∈ B k) : k = x := by
        unfold B at h
        split at h
        · assumption
        split at h
        · rename_i hk
          have e : z = k := h
          exact (hz (e.symm ▸ hk)).elim
        · exact h.elim
      exact ne ((eq i hi).trans (eq j hj).symm)
    · intro i j e
      have hi := self i (full e)
      have hj := self j (full e.symm)
      rcases edges e with old | ⟨rfl,w,hw,h⟩ | ⟨rfl,w,hw,h⟩
      · exact ⟨i,hi,j,hj,old⟩
      · exact ⟨w,by simpa [B] using hw,j,hj,h⟩
      · exact ⟨i,hi,w,by simpa [B] using hw,h.symm⟩
  exact P.excluded ex

#print axioms Compression.contain
#print axioms Compression.disjoint
#print axioms Compression.touches
#print axioms Compression.lift
#print axioms Compression.minor
#print axioms Compression.excluded
#print axioms excluded_subgraph
#print axioms excluded_absorb

end GNRS.Column
