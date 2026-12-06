; ModuleID = 'source.c'
source_filename = "source.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

; Function Attrs: nounwind
define dso_local void @probe() local_unnamed_addr #0 {
entry:
  %buffer = alloca [4 x i8], align 4
  call void @llvm.lifetime.start.p0(i64 4, ptr nonnull %buffer) #3
  store i32 117901063, ptr %buffer, align 4
  call void @observe(ptr noundef nonnull %buffer, i64 noundef 4) #3
  store volatile i8 0, ptr %buffer, align 4, !tbaa !2
  %arrayidx3 = getelementptr inbounds nuw i8, ptr %buffer, i64 1
  store volatile i8 0, ptr %arrayidx3, align 1, !tbaa !2
  %arrayidx5 = getelementptr inbounds nuw i8, ptr %buffer, i64 2
  store volatile i8 0, ptr %arrayidx5, align 2, !tbaa !2
  %arrayidx7 = getelementptr inbounds nuw i8, ptr %buffer, i64 3
  store volatile i8 0, ptr %arrayidx7, align 1, !tbaa !2
  call void @llvm.lifetime.end.p0(i64 4, ptr nonnull %buffer) #3
  ret void
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(i64 immarg, ptr captures(none)) #1

declare void @observe(ptr noundef, i64 noundef) local_unnamed_addr #2

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(i64 immarg, ptr captures(none)) #1

attributes #0 = { nounwind "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-features"="+cx8,+mmx,+sse,+sse2,+x87" }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-features"="+cx8,+mmx,+sse,+sse2,+x87" }
attributes #3 = { nounwind }

!llvm.module.flags = !{!0}
!llvm.ident = !{!1}

!0 = !{i32 1, !"wchar_size", i32 4}
!1 = !{!"Apple clang version 21.0.0 (clang-2100.1.1.101)"}
!2 = !{!3, !3, i64 0}
!3 = !{!"omnipotent char", !4, i64 0}
!4 = !{!"Simple C/C++ TBAA"}
