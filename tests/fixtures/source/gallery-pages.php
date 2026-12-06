<?php
declare(strict_types=1);

function galleryPage(string $key): ?string
{
    return match ($key) {
        'note' => require __DIR__ . '/gallery-note.php',
        'credits' => include __DIR__ . '/gallery-credits.php',
        default => null,
    };
}

function galleryLabel(string $key): ?string
{
    $labels = ['sky' => 'blue', 'tree' => 'green'];
    return $labels[$key] ?? null;
}
