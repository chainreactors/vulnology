class Parent {
  descendant?: Grandchild;
  read(child: Child): number { return child.value; }
}
class Child extends Parent { value: number = 1; }
class Grandchild extends Child {}
class Other {
  value: number = 2;
  get(): number { return this.value; }
}
class Peer {
  read(other: Other): number { return other.value; }
  call(other: Other): number { return other.get(); }
}
class Own {
  value: number = 3;
  read(): number { return this.value; }
  shadow(Grandchild: number): number { return Grandchild; }
}
