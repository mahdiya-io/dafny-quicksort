predicate SplitPoint(a: array<int>, p: int)
  requires 0 <= p <= a.Length
  reads a
{
  forall i, j :: 0 <= i < p <= j < a.Length ==> a[i] <= a[j]
}

twostate predicate SwapFrame(a: array<int>, lo: int, hi: int)
  requires 0 <= lo <= hi <= a.Length
  reads a
{
  (forall i :: 0 <= i < lo || hi <= i < a.Length ==> a[i] == old(a[i]))
    && multiset(a[..]) == old(multiset(a[..]))
}

method MedianOfThree(a: array<int>, lo: int, hi: int) returns (pivotIndex: int)
  requires 0 <= lo < hi <= a.Length
  ensures lo <= pivotIndex < hi
{
  // Compare the two ends and the middle, then return the middle-sized value's index.
  var mid := lo + (hi - lo) / 2;

  if (a[mid] <= a[lo] && a[lo] <= a[hi - 1])
      || (a[hi - 1] <= a[lo] && a[lo] <= a[mid]) {
    pivotIndex := lo;
  } else if (a[lo] <= a[mid] && a[mid] <= a[hi - 1])
      || (a[hi - 1] <= a[mid] && a[mid] <= a[lo]) {
    pivotIndex := mid;
  } else {
    pivotIndex := hi - 1;
  }
}

method Partition(a: array<int>, lo: int, hi: int) returns (p: int)
  requires 0 <= lo < hi <= a.Length
  requires SplitPoint(a, lo) && SplitPoint(a, hi)
  modifies a
  ensures lo <= p < hi
  ensures forall i :: lo <= i < p ==> a[i] < a[p]
  ensures forall i :: p < i < hi ==> a[p] <= a[i]
  ensures SplitPoint(a, lo) && SplitPoint(a, hi)
  ensures SwapFrame(a, lo, hi)
{
  // median-of-three optimization
  var pivotIndex := MedianOfThree(a, lo, hi);

  // put the median at lo so partition loop can keep using that position
  if pivotIndex != lo {
    a[lo], a[pivotIndex] := a[pivotIndex], a[lo];
  }

  var pivot := a[lo];
  var n := lo + 1;
  var m := hi;

  while n < m
    invariant lo + 1 <= n <= m <= hi
    invariant a[lo] == pivot
    invariant forall i :: lo + 1 <= i < n ==> a[i] < pivot
    invariant forall i :: m <= i < hi ==> pivot <= a[i]
    invariant SplitPoint(a, lo) && SplitPoint(a, hi)
    invariant forall i :: 0 <= i < lo || hi <= i < a.Length ==> a[i] == old(a[i])
    invariant multiset(a[..]) == old(multiset(a[..]))
    decreases m - n
  {
    if a[n] < pivot {
      n := n + 1;
    } else {
      // move this value into the upper part
      // the new value at n is still unchecked
      a[n], a[m - 1] := a[m - 1], a[n];
      m := m - 1;
    }
  }

  p := m - 1;
  a[lo], a[p] := a[p], a[lo];
}
