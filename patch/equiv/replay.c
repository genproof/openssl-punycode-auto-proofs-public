/* replay.c DIR...: every file of every DIR through LLVMFuzzerTestOneInput: the corpus under another compiler or under coverage. */
#include <dirent.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <sys/stat.h>
int LLVMFuzzerInitialize(int *, char ***);
int LLVMFuzzerTestOneInput(const uint8_t *, size_t);
int main(int c, char **v)
{
    int i; unsigned long n = 0;
    LLVMFuzzerInitialize(&c, &v);
    for (i = 1; i < c; i++) {
        DIR *d = opendir(v[i]); struct dirent *e;
        if (!d) { perror(v[i]); return 2; }
        while ((e = readdir(d)) != NULL) {
            char p[4096]; struct stat st; FILE *f; uint8_t *b;
            snprintf(p, sizeof p, "%s/%s", v[i], e->d_name);
            if (stat(p, &st) || !S_ISREG(st.st_mode)) continue;
            b = malloc(st.st_size + 1); f = fopen(p, "rb");
            if (f == NULL || fread(b, 1, st.st_size, f) != (size_t)st.st_size) return 3;
            fclose(f);
            LLVMFuzzerTestOneInput(b, st.st_size);
            free(b); n++;
        }
        closedir(d);
    }
    fprintf(stderr, "replayed %lu inputs\n", n);
    return 0;
}
