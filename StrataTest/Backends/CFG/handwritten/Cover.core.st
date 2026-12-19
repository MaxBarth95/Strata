program Core;

// A cover holds if some run reaches it with its formula true.
procedure Cover(x : int)
{
  cover [positive]: int.gt(x, 0);
  if (int.gt(x, 10)) {
    assume [never]: false;
    cover [dead]: true;
  }
};
