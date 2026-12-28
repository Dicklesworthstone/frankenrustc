; What objects of compilers and assemblers contain: groups, weak and common symbols, thread-locals, constructors, unwind
; tables, sections to merge, and places without contents. `llc` of the pinned toolchain makes an object of it for each
; processor. The part for one processor only is in the test.

$shared = comdat any
$chosen = comdat nodeduplicate

@counter = global i32 7, align 4
@zeros = global [100000 x i8] zeroinitializer, align 64
@tentative = common global [3 x i64] zeroinitializer, align 16
@from_elsewhere = external global i32
@maybe = extern_weak global i32
@table = internal constant [3 x ptr] [ptr @first, ptr @weak_one, ptr @from_elsewhere], align 8
@greeting = private unnamed_addr constant [6 x i8] c"hello\00", align 1
@sixteen = private unnamed_addr constant [16 x i8] c"0123456789abcdef", align 16
@per_thread = thread_local global i64 5, align 8
@per_thread_zero = internal thread_local global [40 x i8] zeroinitializer, align 32
@far_per_thread = external thread_local global i32
@in_group = linkonce_odr constant i32 11, comdat($shared), align 4
@kept = global i32 1, section "odd name", comdat($chosen), align 4
@used_name = hidden global ptr @greeting, align 8
@other_name = alias i32, ptr @counter

@llvm.global_ctors = appending global [2 x { i32, ptr, ptr }] [
  { i32, ptr, ptr } { i32 65535, ptr @starts, ptr null },
  { i32, ptr, ptr } { i32 101, ptr @starts_first, ptr @in_group }
]
@llvm.global_dtors = appending global [1 x { i32, ptr, ptr }] [{ i32, ptr, ptr } { i32 65535, ptr @starts, ptr null }]
@llvm.used = appending global [1 x ptr] [ptr @table], section "llvm.metadata"

declare void @elsewhere(ptr)
declare i32 @__gxx_personality_v0(...)

define i32 @first(i32 %x) uwtable {
  %a = load i32, ptr @counter
  %b = load i32, ptr @from_elsewhere
  %c = load i32, ptr @per_thread
  %d = load i32, ptr @far_per_thread
  %e = add i32 %a, %b
  %f = add i32 %c, %d
  %g = add i32 %e, %f
  %h = add i32 %g, %x
  call void @elsewhere(ptr @greeting)
  call void @elsewhere(ptr @sixteen)
  call void @elsewhere(ptr @per_thread_zero)
  call void @elsewhere(ptr @maybe)
  ret i32 %h
}

define weak i32 @weak_one() uwtable {
  ret i32 1
}

define protected void @with_landing() uwtable personality ptr @__gxx_personality_v0 {
  invoke void @elsewhere(ptr @table) to label %ok unwind label %pad
ok:
  ret void
pad:
  %caught = landingpad { ptr, i32 } cleanup
  resume { ptr, i32 } %caught
}

define linkonce_odr hidden i32 @in_group_too() uwtable comdat($shared) {
  %a = load i32, ptr @in_group
  ret i32 %a
}

define internal void @starts() {
  ret void
}

define internal void @starts_first() {
  ret void
}
