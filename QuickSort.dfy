include "Partition.dfy"

predicate Sorted(a: array<int>, lo: int, hi: int)
  requires 0 <= lo <= hi <= a.Length
  reads a
{
  forall i, j :: lo <= i < j < hi ==> a[i] <= a[j]
}

twostate predicate SortFrame(a: array<int>, lo: int, hi: int)
  requires 0 <= lo <= hi <= a.Length
  reads a
{
  (forall i :: 0 <= i < lo || hi <= i < a.Length ==> a[i] == old(a[i]))
    && multiset(a[..]) == old(multiset(a[..]))
}

method QuickSort(a: array<int>)
  modifies a
  ensures Sorted(a, 0, a.Length)
  ensures multiset(a[..]) == old(multiset(a[..]))
{
  // every item on one side of lo and hi is already in sorted-frame position
  QuickSortAux(a, 0, a.Length);
}

method QuickSortAux(a: array<int>, lo: int, hi: int)
  requires 0 <= lo <= hi <= a.Length
  requires SplitPoint(a, lo) && SplitPoint(a, hi)
  modifies a
  ensures Sorted(a, lo, hi)
  ensures SplitPoint(a, lo) && SplitPoint(a, hi)
  ensures SortFrame(a, lo, hi)
  decreases hi - lo
{
  if hi - lo <= 1 {
    // a zero- or one-element segment is already sorted.
  } else {
    var p := Partition(a, lo, hi);

    // first sort everything strictly below the pivot.
    QuickSortAux(a, lo, p);

    // then sort everything strictly above the pivot.
    QuickSortAux(a, p + 1, hi);
  }
}
