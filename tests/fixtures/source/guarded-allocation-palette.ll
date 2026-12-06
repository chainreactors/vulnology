; ModuleID = 'source.c'
source_filename = "source.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

; Function Attrs: noinline nounwind optnone
define dso_local void @Paint(i32 noundef %rows, i32 noundef %column, i8 noundef zeroext %colour) #0 {
entry:
  %rows.addr = alloca i32, align 4
  %column.addr = alloca i32, align 4
  %colour.addr = alloca i8, align 1
  %swatches = alloca [12 x i8], align 1
  %bytes = alloca i32, align 4
  %tiles = alloca ptr, align 8
  store i32 %rows, ptr %rows.addr, align 4
  store i32 %column, ptr %column.addr, align 4
  store i8 %colour, ptr %colour.addr, align 1
  %0 = load i32, ptr %column.addr, align 4
  %cmp = icmp ult i32 %0, 12
  br i1 %cmp, label %if.then, label %if.end

if.then:                                          ; preds = %entry
  %1 = load i8, ptr %colour.addr, align 1
  %2 = load i32, ptr %column.addr, align 4
  %idxprom = zext i32 %2 to i64
  %arrayidx = getelementptr inbounds nuw [12 x i8], ptr %swatches, i64 0, i64 %idxprom
  store volatile i8 %1, ptr %arrayidx, align 1
  br label %if.end

if.end:                                           ; preds = %if.then, %entry
  %3 = load i32, ptr %rows.addr, align 4
  %cmp1 = icmp ugt i32 %3, 63
  br i1 %cmp1, label %if.then2, label %if.end3

if.then2:                                         ; preds = %if.end
  br label %return

if.end3:                                          ; preds = %if.end
  %4 = load i32, ptr %rows.addr, align 4
  %mul = mul i32 %4, 4
  %add = add i32 %mul, 1
  store i32 %add, ptr %bytes, align 4
  %5 = load i32, ptr %bytes, align 4
  %conv = zext i32 %5 to i64
  %call = call ptr @malloc(i64 noundef %conv) #2
  store ptr %call, ptr %tiles, align 8
  %6 = load ptr, ptr %tiles, align 8
  %cmp4 = icmp eq ptr %6, null
  br i1 %cmp4, label %if.then6, label %if.end7

if.then6:                                         ; preds = %if.end3
  br label %return

if.end7:                                          ; preds = %if.end3
  %7 = load i32, ptr %column.addr, align 4
  %8 = load i32, ptr %bytes, align 4
  %cmp8 = icmp ult i32 %7, %8
  br i1 %cmp8, label %if.then10, label %if.end13

if.then10:                                        ; preds = %if.end7
  %9 = load i8, ptr %colour.addr, align 1
  %10 = load ptr, ptr %tiles, align 8
  %11 = load i32, ptr %column.addr, align 4
  %idxprom11 = zext i32 %11 to i64
  %arrayidx12 = getelementptr inbounds nuw i8, ptr %10, i64 %idxprom11
  store i8 %9, ptr %arrayidx12, align 1
  br label %if.end13

if.end13:                                         ; preds = %if.then10, %if.end7
  %12 = load ptr, ptr %tiles, align 8
  call void @free(ptr noundef %12) #2
  br label %return

return:                                           ; preds = %if.end13, %if.then6, %if.then2
  ret void
}

; Function Attrs: nounwind
declare ptr @malloc(i64 noundef) #1

; Function Attrs: nounwind
declare void @free(ptr noundef) #1

attributes #0 = { noinline nounwind optnone "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-features"="+cx8,+mmx,+sse,+sse2,+x87" }
attributes #1 = { nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-features"="+cx8,+mmx,+sse,+sse2,+x87" }
attributes #2 = { nounwind }

!llvm.module.flags = !{!0}
!llvm.ident = !{!1}

!0 = !{i32 1, !"wchar_size", i32 4}
!1 = !{!"Apple clang version 21.0.0 (clang-2100.1.1.101)"}
