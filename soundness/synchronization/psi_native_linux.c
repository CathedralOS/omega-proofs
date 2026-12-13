// Linux x86-64 host boundary. The proposed ELF path is never reopened.
#define _GNU_SOURCE
#include <fcntl.h>
#include <lean/lean.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <unistd.h>

#if !defined(__linux__) || !defined(__x86_64__) || defined(__ILP32__)
#error "PSISYNC native requires Linux x86-64"
#endif

LEAN_EXPORT lean_obj_res omega_psi_exec_page(b_lean_obj_arg page) {
    if (lean_sarray_size(page) == 4096) {
        int fd = (int)syscall(SYS_memfd_create, "omega-psi", MFD_CLOEXEC | MFD_ALLOW_SEALING);
        if (fd >= 0) {
            const int seals = F_SEAL_WRITE | F_SEAL_GROW | F_SEAL_SHRINK | F_SEAL_SEAL;
            if (write(fd, lean_sarray_cptr(page), 4096) == 4096 &&
                fcntl(fd, F_ADD_SEALS, seals) == 0) {
                char *const argv[] = {"omega-psi", NULL};
                char *const envp[] = {NULL};
                fexecve(fd, argv, envp);
            }
            close(fd);
        }
    }
    // Successful exec never returns. Every other outcome is a host failure.
    return lean_io_result_mk_ok(lean_box_uint32(125));
}
