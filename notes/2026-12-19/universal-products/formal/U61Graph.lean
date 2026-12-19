import UCarry

/-!
Completeness of the 61/49 transfer graph. Its incoming edges read the
two last digits. Backwards from balance zero, the only other possible
balances are 6 and 14, both excluded by a single digit modulo four.
The proof counts actual pairs, with one empty pair at length zero.
-/

namespace DP.Gen.Rate

-- A separate name avoids duplicate private match equations during replay
-- of the two modules over Init. Equality is checked at every state.
def graphOffset : State → Int
  | .m5 => -5
  | .m4 => -4
  | .s0 => 0
  | .s5 => 5
  | .s8 => 8
  | .s9 => 9
  | .s11 => 11
  | .s12 => 12
  | .s15 => 15
  | .s20 => 20
  | .s24 => 24
  | .s25 => 25

theorem graphOffset_eq (t : State) : graphOffset t = offset t := by
  cases t <;> rfl

def incoming : State → List (State × Nat × Nat)
  | .m5  => [(.s20,2,3)]
  | .m4  => [(.s5,2,2),(.s8,3,3)]
  | .s0  => [(.s9,3,3)]
  | .s5  => [(.m5,3,2)]
  | .s8  => [(.s8,2,2),(.s11,3,3)]
  | .s9  => [(.m4,3,2)]
  | .s11 => [(.s24,2,3)]
  | .s12 => [(.s9,2,2),(.s12,3,3)]
  | .s15 => [(.s25,2,3)]
  | .s20 => [(.s11,2,2)]
  | .s24 => [(.s12,2,2),(.s15,3,3)]
  | .s25 => [(.s0,3,2)]

private theorem excluded {n x y : Nat} (hx : Word n x) (hy : Word n y) :
    49*(x : Int)-61*(y : Int) ≠ 6 ∧ 49*(x : Int)-61*(y : Int) ≠ 14 := by
  cases hx <;> cases hy <;> omega

private theorem certificate_edges (t : State) (a b : Nat)
    (ha : a = 2 ∨ a = 3) (hb : b = 2 ∨ b = 3) :
    let d := graphOffset t - 49*(a : Int) + 61*(b : Int)
    d % 4 ≠ 0 ∨ d / 4 = 6 ∨ d / 4 = 14 ∨
    (incoming t).any (fun e => decide (graphOffset e.1 = d/4 ∧ e.2 = (a,b))) = true := by
  cases t <;> rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

/-- Every last digit pair of a solution has a predecessor in the graph.
Iterating this backwards keeps *all* high-word prefixes in the graph. -/
theorem predecessor {n x y a b : Nat} {t : State}
    (hx : Word n x) (hy : Word n y)
    (ha : a = 2 ∨ a = 3) (hb : b = 2 ∨ b = 3)
    (h : 49*((4*x+a : Nat) : Int)-61*((4*y+b : Nat) : Int) = graphOffset t) :
    ∃ s, (s,a,b) ∈ incoming t ∧ 49*(x : Int)-61*(y : Int) = graphOffset s := by
  have he := certificate_edges t a b ha hb
  have hd := excluded hx hy
  dsimp only at he
  rcases he with h0 | h6 | h14 | hh
  · omega
  · omega
  · omega
  obtain ⟨⟨s,c,d⟩,hm,hc⟩ := List.any_eq_true.mp hh
  obtain ⟨ho,eq⟩ := of_decide_eq_true hc
  change (c,d) = (a,b) at eq
  exact ⟨s,eq ▸ hm,by dsimp only at ho; omega⟩

private def appendPair (e : State × Nat × Nat) (p : Nat × Nat) :=
  (4*p.1+e.2.1,4*p.2+e.2.2)

def graphPairs : Nat → State → List (Nat × Nat)
  | 0, t => if t = .s0 then [(0,0)] else []
  | n+1, t => (incoming t).flatMap (fun e => (graphPairs n e.1).map (appendPair e))

theorem graphPairs_length (n : Nat) (t : State) :
    (graphPairs n t).length = paths n t := by
  induction n generalizing t with
  | zero => cases t <;> decide
  | succ n ih =>
    cases t <;> simp [graphPairs, paths, incoming, step, ih]

theorem graphPairs_complete {n x y : Nat} {t : State}
    (hx : Word n x) (hy : Word n y)
    (h : 49*(x : Int)-61*(y : Int) = graphOffset t) : (x,y) ∈ graphPairs n t := by
  induction hx generalizing y t with
  | nil =>
    cases hy
    cases t <;> simp [graphOffset,graphPairs] at *
  | @put n x a hx ha ih =>
    cases hy with
    | @put _ y b hy hb =>
      obtain ⟨s,hm,ho⟩ := predecessor hx hy ha hb h
      rw [graphPairs]
      exact List.mem_flatMap.mpr ⟨(s,a,b),hm,List.mem_map.mpr ⟨(x,y),ih hy ho,rfl⟩⟩

private theorem checked_edges (t : State) :
    (∀ e ∈ incoming t,
      (e.2.1 = 2 ∨ e.2.1 = 3) ∧ (e.2.2 = 2 ∨ e.2.2 = 3) ∧
       4*graphOffset e.1 + 49*(e.2.1 : Int) - 61*(e.2.2 : Int) = graphOffset t) ∧
    (incoming t).Pairwise (fun e f => e.2.1 ≠ f.2.1) := by
  cases t <;> decide

theorem mem_graphPairs {n x y : Nat} {t : State} :
    (x,y) ∈ graphPairs n t ↔
      Word n x ∧ Word n y ∧ 49*(x : Int)-61*(y : Int) = graphOffset t := by
  refine ⟨?_,fun ⟨hx,hy,h⟩ => graphPairs_complete hx hy h⟩
  intro hm
  induction n generalizing x y t with
  | zero =>
    rw [graphPairs] at hm
    split at hm
    · rename_i h
      subst t
      obtain ⟨rfl,rfl⟩ : x=0 ∧ y=0 := by simpa using hm
      exact ⟨.nil,.nil,by decide⟩
    · simp at hm
  | succ n ih =>
    rw [graphPairs] at hm
    obtain ⟨⟨s,a,b⟩,he,hp⟩ := List.mem_flatMap.mp hm
    obtain ⟨⟨u,v⟩,huv,eq⟩ := List.mem_map.mp hp
    obtain ⟨hu,hv,ho⟩ := ih huv
    obtain ⟨ha,hb,h⟩ := (checked_edges t).1 _ he
    simp only [appendPair,Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact ⟨.put hu ha,.put hv hb,by dsimp only at h ho; omega⟩

theorem graphPairs_nodup (n : Nat) (t : State) : (graphPairs n t).Nodup := by
  induction n generalizing t with
  | zero => cases t <;> decide
  | succ n ih =>
    rw [graphPairs]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro e _
      apply List.pairwise_map.mpr
      refine List.Pairwise.imp ?_ (ih e.1)
      rintro ⟨u,v⟩ ⟨x,y⟩ ne eq
      simp only [appendPair,Prod.mk.injEq] at eq
      exact ne (Prod.ext (by dsimp; omega) (by dsimp; omega))
    · refine List.Pairwise.imp_of_mem ?_ (checked_edges t).2
      intro e f he hf ne p hp q hq eq
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hp
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hq
      have ha := ((checked_edges t).1 _ he).1
      have hb := ((checked_edges t).1 _ hf).1
      simp only [appendPair,Prod.mk.injEq] at eq
      omega

private theorem toWord {k x : Nat} (h : x ∈ words 4 2 3 k) : Word k x := by
  induction k generalizing x with
  | zero => simp [words] at h
  | succ k ih =>
    cases k with
    | zero =>
      have : x = 2 ∨ x = 3 := by simpa [words] using h
      rcases this with rfl | rfl
      · exact .put (v := 0) (d := 2) .nil (by decide)
      · exact .put (v := 0) (d := 3) .nil (by decide)
    | succ n =>
      rw [words,List.mem_append,List.mem_map,List.mem_map] at h
      rcases h with ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩
      · exact .put (ih hu) (.inl rfl)
      · exact .put (ih hu) (.inr rfl)

/-- Direct enumeration independent of the graph. -/
def ratioPairs (k : Nat) : List (Nat × Nat) :=
  if k = 0 then [(0,0)]
  else (pairs 4 2 3 k).filter (fun p => decide (49*p.1 = 61*p.2))

def ratioCount (k : Nat) : Nat := (ratioPairs k).length

theorem mem_ratioPairs {k x y : Nat} :
    (x,y) ∈ ratioPairs k ↔ Word k x ∧ Word k y ∧ 49*x = 61*y := by
  by_cases hk : k = 0
  · subst k
    simp [ratioPairs]
    constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨.nil,.nil,rfl⟩
    · rintro ⟨hx,hy,_⟩
      cases hx; cases hy
      exact ⟨rfl,rfl⟩
  have hp : 0 < k := by omega
  rw [ratioPairs, if_neg hk, List.mem_filter, pairs, PairList.mem_table, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hx,hy,_⟩,e⟩
    exact ⟨toWord hx,toWord hy,e⟩
  · rintro ⟨hx,hy,e⟩
    exact ⟨⟨(mem_words hp (by decide) (by decide) (by decide)).mpr (valid hp hx),
      (mem_words hp (by decide) (by decide) (by decide)).mpr (valid hp hy),by omega⟩,e⟩

theorem ratioPairs_nodup (k : Nat) : (ratioPairs k).Nodup := by
  unfold ratioPairs
  split
  · decide
  · exact (pairs_nodup 4 (by decide) (by decide) k).sublist List.filter_sublist

theorem ratioPairs_graph {k : Nat} {p : Nat × Nat} :
    p ∈ ratioPairs k ↔ p ∈ graphPairs k .s0 := by
  obtain ⟨x,y⟩ := p
  rw [mem_ratioPairs,mem_graphPairs]
  simp only [graphOffset]
  constructor
  · rintro ⟨hx,hy,e⟩
    exact ⟨hx,hy,by omega⟩
  · rintro ⟨hx,hy,e⟩
    exact ⟨hx,hy,by omega⟩

private theorem list_length_le {xs ys : List (Nat × Nat)}
    (h : xs.Nodup) (hs : xs ⊆ ys) : xs.length ≤ ys.length := by
  let g (i : Nat) := ys[i]?.getD (0,0)
  have hc : Codes (fun p => p ∈ ys) ys.length := by
    refine coded_image (interval_codes ys.length) g ?_
    intro p hp
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hp
    refine ⟨i,hi,?_⟩
    simp [g,List.getElem?_eq_getElem hi,he]
  exact length_le_codes hc h (fun _ hm => hs hm)

/-- At every length the path count is exactly the number of word pairs. -/
theorem ratioCount_eq (k : Nat) : ratioCount k = paths k .s0 := by
  rw [ratioCount,← graphPairs_length]
  exact Nat.le_antisymm
    (list_length_le (ratioPairs_nodup k) (fun _ h => ratioPairs_graph.mp h))
    (list_length_le (graphPairs_nodup k .s0) (fun _ h => ratioPairs_graph.mpr h))

end DP.Gen.Rate
